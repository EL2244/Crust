import NistP.Field.Towers
import NistP.Field.Variants

/-!
# The tower product with open columns

The scalar unit computes the six small products of `mod3Mul` and stores each column as a low part of 58 bits and
a high part (`scaled_column`: the two words of the column on operands scaled by 8). The vector unit adds the
parts up with their signs, in 64-bit words, together with a multiple `κ p` of the prime that keeps every limb from
being negative. The least such multiple is `5 p`.
-/
namespace NistP.Limbs

set_option exponentiation.threshold 600

/-- Column `k` of nine from the columns `M i` of `A i · B i` and `Q i j` of `(A i + A j) · (B i + B j)`. -/
def towerJoin (M : ℕ → ℕ → ℤ) (Q : ℕ → ℕ → ℕ → ℤ) (k : ℕ) : ℤ :=
  match k % 3 with
  | 0 => M 0 (k / 3) + timesS 2 (fun t => Q 1 2 t - M 1 t - M 2 t) (k / 3)
  | 1 => Q 0 1 (k / 3) - M 0 (k / 3) - M 1 (k / 3) + timesS 2 (M 2) (k / 3)
  | _ => Q 0 2 (k / 3) - M 0 (k / 3) - M 2 (k / 3) + M 1 (k / 3)

/-- The columns of `A i · B i` in `ℤ[u]/(u^3 - 2)`. -/
def towerM (a b : ℕ → ℤ) (i l : ℕ) : ℤ := wrapMul 2 3 (fun t => a (3 * t + i)) (fun t => b (3 * t + i)) l

/-- The columns of `(A i + A j) · (B i + B j)`. -/
def towerQ (a b : ℕ → ℤ) (i j l : ℕ) : ℤ :=
  wrapMul 2 3 (fun t => a (3 * t + i) + a (3 * t + j)) (fun t => b (3 * t + i) + b (3 * t + j)) l

/-- The part `f` (low or high) of every small column, added up as in column `k` of the product. -/
def towerPart (f : ℤ → ℤ) (a b : ℕ → ℤ) (k : ℕ) : ℤ :=
  towerJoin (fun i l => f (towerM a b i l)) (fun i j l => f (towerQ a b i j l)) k

/-- Limb `i` of the recombined product: the low parts of column `i`, the high parts of column `i - 1` (of column 8,
doubled, for limb 0) and limb `i` of `κ p`. -/
def openLimb (κ : ℤ) (a b : ℕ → ℤ) (i : ℕ) : ℤ :=
  towerPart (· % 2 ^ 58) a b i
    + (if i = 0 then 2 * towerPart (· / 2 ^ 58) a b 8 else towerPart (· / 2 ^ 58) a b (i - 1))
    + κ * (2 ^ mixWidth 521 9 i - 1)

theorem towerJoin_eq (a b : ℕ → ℤ) {k : ℕ} (hk : k < 9) :
    towerJoin (towerM a b) (towerQ a b) k = mixMul 521 9 a b k := by
  rw [mixMul_nine a b hk]
  interval_cases k <;> simp [towerJoin, towerM, towerQ, timesS, wrapMul, sumTo] <;> ring

theorem width9 : ∀ i < 9, mixWidth 521 9 i = if i = 8 then 57 else 58 := by decide

theorem towerPart_split (a b : ℕ → ℤ) {k : ℕ} (hk : k < 9) :
    towerPart (· % 2 ^ 58) a b k = mixMul 521 9 a b k - towerPart (· / 2 ^ 58) a b k * 2 ^ 58 := by
  rw [← towerJoin_eq a b hk]
  interval_cases k <;> simp [towerPart, towerJoin, timesS] <;> omega

/-- The low parts of a column: four are subtracted in column 0 and two elsewhere; at most three are added. -/
theorem towerPart_low (a b : ℕ → ℤ) {k : ℕ} (hk : k < 9) :
    -(if k = 0 then 4 else 2) * (2 ^ 58 - 1) ≤ towerPart (· % 2 ^ 58) a b k ∧
      towerPart (· % 2 ^ 58) a b k ≤ (if k < 2 then 3 else 2) * (2 ^ 58 - 1) := by
  interval_cases k <;> simp [towerPart, towerJoin, timesS] <;> omega

/-- STATUS: The recombined limbs have the value of the product modulo `2^521 - 1`, for any multiple of `p`. -/
theorem openLimb_modEq (κ : ℤ) (a b : ℕ → ℤ) :
    mixVal 521 9 (openLimb κ a b) ≡ mixVal 521 9 a * mixVal 521 9 b [ZMOD 2 ^ 521 - 1] := by
  refine Int.ModEq.trans ?_ (mixVal_mixMul a b)
  have e := fun k hk => towerPart_split a b (k := k) hk
  have p : ∀ i < 9, mixPos 521 9 i = 58 * i := fun i hi => (mix521_9_18.1 i hi).1
  refine Int.modEq_iff_dvd.2 ⟨2 * towerPart (· / 2 ^ 58) a b 8 - κ, ?_⟩
  simp only [mixVal, valAt, sumTo, openLimb]
  generalize towerPart (· % 2 ^ 58) a b = lo at *
  generalize towerPart (· / 2 ^ 58) a b = hi at *
  simp [e, p, width9]
  ring

/-- STATUS: With `5 p` or more, no recombined limb is negative, whatever the size of the (non-negative) limbs of
the factors. -/
theorem openLimb_nonneg {κ : ℤ} (hκ : 5 ≤ κ) {a b : ℕ → ℤ} (ha : ∀ i < 9, 0 ≤ a i) (hb : ∀ i < 9, 0 ≤ b i)
    {i : ℕ} (hi : i < 9) : 0 ≤ openLimb κ a b i := by
  have j : (if i = 0 then 8 else i - 1) < 9 := by split_ifs <;> omega
  have h1 := (towerPart_low a b hi).1
  have h2 := (towerPart_low a b j).2
  have h3 := towerPart_split a b j
  have h4 := mixMul_nonneg (N := 521) ha hb (if i = 0 then 8 else i - 1)
  unfold openLimb
  clear j ha hb
  interval_cases i <;> simp [width9] at * <;> omega

/-- STATUS: `4 p` is too small, and so is `3 p`: for `a = 1 + t^5` and `b = 2 t^3 + M t^5 + M t^6`, `M = 2^58 - 1`,
limb 8 is negative. -/
theorem openLimb_four :
    let a := ofList [1, 0, 0, 0, 0, 1, 0, 0, 0]
    let b := ofList [0, 0, 0, 2, 0, 2 ^ 58 - 1, 2 ^ 58 - 1, 0, 0]
    openLimb 4 a b 8 = -2 ∧ openLimb 3 a b 8 = -(2 ^ 57 + 1) := by decide +kernel

/-- STATUS: For magnitudes with `m n ≤ 3` every small column is below `2^122`, so that 64 times it fits two words,
and with `5 p` to `12 p` every recombined limb is a 64-bit word. -/
theorem openLimb_fits {κ : ℤ} (hκ : 5 ≤ κ) (hκ' : κ ≤ 12) {a b : ℕ → ℤ} {m n : ℕ} (ha : Mag 9 unit9 m a)
    (hb : Mag 9 unit9 n b) (h : m * n ≤ 3) :
    (∀ i < 3, ∀ j < 3, ∀ l < 3, 0 ≤ towerM a b i l ∧ towerM a b i l < 2 ^ 122 ∧
      0 ≤ towerQ a b i j l ∧ towerQ a b i j l < 2 ^ 122) ∧
    ∀ i < 9, 0 ≤ openLimb κ a b i ∧ openLimb κ a b i < 2 ^ 64 := by
  have hu : ∀ i < 9, unit9 i ≤ 2 ^ 58 + 2 ^ 16 := by decide +kernel
  have hmn : (m : ℤ) * n ≤ 3 := by exact_mod_cast h
  have small : ∀ x y : ℕ → ℤ, (∀ t < 3, 0 ≤ x t ∧ x t ≤ m * (2 ^ 59 + 2 ^ 17)) →
      (∀ t < 3, 0 ≤ y t ∧ y t ≤ n * (2 ^ 59 + 2 ^ 17)) → ∀ l < 3,
      0 ≤ wrapMul 2 3 x y l ∧ wrapMul 2 3 x y l < 2 ^ 122 := fun x y hx hy l hl => by
    have q : ∀ s < 3, ∀ t < 3, 0 ≤ x s * y t ∧ x s * y t ≤ 3 * (2 ^ 59 + 2 ^ 17) ^ 2 := fun s hs t ht =>
      ⟨mul_nonneg (hx s hs).1 (hy t ht).1,
        (mul_le_mul (hx s hs).2 (hy t ht).2 (hy t ht).1 (by positivity)).trans (by nlinarith)⟩
    have := q 0 (by norm_num) 0 (by norm_num); have := q 0 (by norm_num) 1 (by norm_num)
    have := q 0 (by norm_num) 2 (by norm_num); have := q 1 (by norm_num) 0 (by norm_num)
    have := q 1 (by norm_num) 1 (by norm_num); have := q 1 (by norm_num) 2 (by norm_num)
    have := q 2 (by norm_num) 0 (by norm_num); have := q 2 (by norm_num) 1 (by norm_num)
    have := q 2 (by norm_num) 2 (by norm_num)
    interval_cases l <;> simp only [wrapMul, sumTo] <;> norm_num <;> constructor <;> linarith
  have one : ∀ {x : ℕ → ℤ} {k : ℕ}, Mag 9 unit9 k x → ∀ i < 9, 0 ≤ x i ∧ x i ≤ k * (2 ^ 58 + 2 ^ 16) :=
    fun hx i hi => ⟨(hx i hi).1, (hx i hi).2.trans (mul_le_mul_of_nonneg_left (hu i hi) (by positivity))⟩
  have two : ∀ {x : ℕ → ℤ} {k : ℕ}, Mag 9 unit9 k x → ∀ i < 3, ∀ j < 3, ∀ t < 3,
      (0 ≤ x (3 * t + i) ∧ x (3 * t + i) ≤ k * (2 ^ 59 + 2 ^ 17)) ∧
      0 ≤ x (3 * t + i) + x (3 * t + j) ∧ x (3 * t + i) + x (3 * t + j) ≤ k * (2 ^ 59 + 2 ^ 17) :=
    fun hx i hi j hj t ht => by
      have := one hx (3 * t + i) (by omega); have := one hx (3 * t + j) (by omega)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  refine ⟨fun i hi j hj l hl => ?_, fun i hi => ⟨openLimb_nonneg hκ (fun i hi => (ha i hi).1)
    (fun i hi => (hb i hi).1) hi, ?_⟩⟩
  · have s := small _ _ (fun t ht => (two ha i hi j hj t ht).1) (fun t ht => (two hb i hi j hj t ht).1) l hl
    have s' := small _ _ (fun t ht => (two ha i hi j hj t ht).2) (fun t ht => (two hb i hi j hj t ht).2) l hl
    exact ⟨s.1, s.2, s'.1, s'.2⟩
  · have j : (if i = 0 then 8 else i - 1) < 9 := by split_ifs <;> omega
    have hB : ∀ k < 9, 0 ≤ mixMul 521 9 unit9 unit9 k ∧
        mixMul 521 9 unit9 unit9 k ≤ (if k = 8 then 8 else 15) * 2 ^ 116 + 2 ^ 80 := by decide +kernel
    have h1 := (towerPart_low a b hi).2
    have h2 := (towerPart_low a b j).1
    have h3 := towerPart_split a b j
    have h4 := (ha.mul (N := 521) hb (if i = 0 then 8 else i - 1)).2.trans
      (mul_le_mul_of_nonneg_right (show ((m * n : ℕ) : ℤ) ≤ 3 by exact_mod_cast h) (hB _ j).1)
    have h5 := (hB _ j).2
    unfold openLimb
    clear j ha hb small one two hB hu hmn h
    generalize mixMul 521 9 unit9 unit9 _ = U at h4 h5
    interval_cases i <;> simp [width9] at * <;> omega

/-- STATUS: One parallel carry takes any nine 64-bit words to limbs below `2^w + 2^6`, limb 0 below `2^58 + 2^7`. -/
theorem parCarry_words {x : ℕ → ℤ} (h : ∀ i < 9, 0 ≤ x i ∧ x i < 2 ^ 64) {i : ℕ} (hi : i < 9) :
    0 ≤ parCarry 1 9 (mixWidth 521 9) x i ∧
      parCarry 1 9 (mixWidth 521 9) x i < 2 ^ mixWidth 521 9 i + if i = 0 then 2 ^ 7 else 2 ^ 6 := by
  have := h (if i = 0 then 8 else i - 1) (by split_ifs <;> omega)
  clear h
  interval_cases i <;> simp [parCarry, width9] at * <;> omega

end NistP.Limbs
