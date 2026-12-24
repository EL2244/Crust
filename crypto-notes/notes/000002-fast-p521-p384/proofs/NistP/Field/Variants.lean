import NistP.Field.TenLimbs

/-!
# Further forms of products, carries and conversions
-/
namespace NistP.Limbs
open Finset

set_option exponentiation.threshold 1100

variable {N L : ℕ}

/-! ## Identities behind cheaper products and squares -/

section Ring
variable {R : Type*} [CommRing R]

/-- STATUS: Three-way Karatsuba with differences (the symmetric product for three terms): six block
products for nine. -/
theorem karatsuba3 (a₀ a₁ a₂ b₀ b₁ b₂ y : R) :
    (a₀ + a₁ * y + a₂ * y ^ 2) * (b₀ + b₁ * y + b₂ * y ^ 2)
      = a₀ * b₀ + (a₀ * b₀ + a₁ * b₁ + (a₀ - a₁) * (b₁ - b₀)) * y
        + (a₀ * b₀ + a₁ * b₁ + a₂ * b₂ + (a₀ - a₂) * (b₂ - b₀)) * y ^ 2
        + (a₁ * b₁ + a₂ * b₂ + (a₁ - a₂) * (b₂ - b₁)) * y ^ 3 + a₂ * b₂ * y ^ 4 := by ring

/-- STATUS: The ring identity behind the square of nine limbs in 36 word products: two products and three
squares of blocks (on limbs: `mod3Sqr_eq`). -/
theorem square_36 (A₀ A₁ A₂ x : R) :
    let U := A₂ * (A₂ + 2 * A₁)
    let V := A₀ * (A₀ + 2 * A₁)
    let S := (A₀ + A₁ + A₂) ^ 2
    let D := A₀ ^ 2 - x ^ 3 * A₂ ^ 2
    (A₀ + x * A₁ + x ^ 2 * A₂) ^ 2 = D + x ^ 3 * U + x * (V - D) + x ^ 2 * (S - U - V) := by
  intro U V S D; simp only [U, V, S, D]; ring

/-- STATUS: The ring identity behind a square of eleven limbs as one limb and two blocks of five
(on limbs: `blockSqr11_eq`, 11 + 15 + 15 + 15 = 56 products by `count_squares`). -/
theorem square_56 (x₀ A B z : R) :
    (x₀ + z * A + z ^ 6 * B) ^ 2
      = x₀ ^ 2 + 2 * x₀ * (z * A + z ^ 6 * B) + (z ^ 2 - z ^ 7) * A ^ 2 + (z ^ 12 - z ^ 7) * B ^ 2
        + z ^ 7 * (A + B) ^ 2 := by ring

/-- STATUS: The transposed two-way product in `R[z]/(z^2 - w)`: three products. -/
theorem transposed2 {z w : R} (h : z ^ 2 = w) (x₀ x₁ y₀ y₁ : R) :
    (x₀ + z * x₁) * (y₀ + z * y₁)
      = y₀ * (x₀ + x₁) + (w * y₁ - y₀) * x₁ + z * (y₀ * (x₀ + x₁) + (y₁ - y₀) * x₀) := by
  subst h; ring

/-- STATUS: A kernel may return any fixed multiple `κ x y` of the product: with elements held as `c a`,
`κ c = 1`, it multiplies (Montgomery's form, halves in ten limbs). -/
theorem free_scaling {κ c : R} (h : κ * c = 1) (a b : R) : κ * (c * a * (c * b)) = c * (a * b) := by
  linear_combination c * a * b * h

end Ring

/-- A 3 × 3 Toeplitz block takes six products, a 4 × 4 block three 2 × 2 blocks. -/
theorem toep_nested (T : ℤ → ℤ) (x : ℕ → ℤ) :
    (∀ r < 3, toep T 3 x (r : ℕ) = toep3 T 1 x r 0) ∧
    ∀ r < 4, toep T 4 x (r : ℕ) = toep2 T 2 x (r / 2) (r % 2 : ℕ) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rw [toep3_eq _ _ _ hr]; simp
  · rw [toep2_eq _ _ _ (by omega)]; congr 1; omega

/-- STATUS: Two levels of Toeplitz blocks: nine limbs by a three-way cut of three-way cuts (6 · 6 = 36
products), twelve limbs by a three-way cut of two-way cuts (6 · 3 · 4 = 72); the counts are in
`count_toeplitz`. -/
theorem toep_two_levels (c : ℤ) (a b : ℕ → ℤ) :
    (∀ k < 9, cuts33 c a b k = wrapMul c 9 a b k) ∧ ∀ k < 12, cuts32 c a b k = wrapMul c 12 a b k := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rw [cuts33, toep3By_eq fun T x => ((toep_nested T x).1 _ (Nat.mod_lt k (by norm_num))).symm,
      toep3_eq _ _ _ (by omega), wrapMul_eq_toep]
    congr 1; omega
  · rw [cuts32, toep3By_eq fun T x => ((toep_nested T x).2 _ (Nat.mod_lt k (by norm_num))).symm,
      toep3_eq _ _ _ (by omega), wrapMul_eq_toep]
    congr 1; omega

/-- STATUS: The symmetric product with its diagonal as prefix sums: column `k` of the product in
`ℤ[t]/(t^L - c)` is `c` times the sum of all `a i b i`, less `c - 1` times those with `i ≤ k`, less the
products of differences. -/
theorem wrapMul_prefix (c : ℤ) (a b : ℕ → ℤ) {k : ℕ} (hk : k < L) :
    wrapMul c L a b k
      = c * ∑ i ∈ range L, a i * b i - (c - 1) * ∑ i ∈ range (k + 1), a i * b i
        - ∑ i ∈ range L, (let j := (k + L - i) % L
          if i < j then (if i ≤ k then 1 else c) * ((a i - a j) * (b i - b j)) else 0) := by
  have e1 := wrapMul_eq_cyclic c a b hk
  have e2 : c * ∑ i ∈ range L, a i * b i - (c - 1) * ∑ i ∈ range (k + 1), a i * b i
      = ∑ i ∈ range L, (if i ≤ k then 1 else c) * (a i * b i) := by
    have : ∑ i ∈ range (k + 1), a i * b i = ∑ i ∈ range L, if i ≤ k then a i * b i else 0 := by
      rw [← sum_filter]; congr 1; ext i; simp; omega
    rw [this, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by split_ifs <;> ring
  have inv := fun f => sum_involution_pairs (L := L) (fun i => (k + L - i) % L)
    (fun i hi => Nat.mod_lt _ (by omega)) (fun i hi => partner_partner hi hk) f
  rw [e1, e2, inv, inv fun i => (if i ≤ k then 1 else c) * (a i * b i), ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  have hw : ((k + L - i) % L ≤ k) = (i ≤ k) := by
    rw [partner_eq hi hk]; split_ifs <;> simp <;> omega
  simp only [partner_partner hi hk, hw]
  by_cases h1 : i < (k + L - i) % L
  · simp only [h1, ite_true]; ring
  · by_cases h2 : i = (k + L - i) % L
    · simp only [ite_false, ← h2, ite_true, lt_irrefl, sub_zero]
    · simp only [h1, h2, ite_false, sub_zero]

/-! ## Nine limbs: further tables -/

/-- STATUS: Nine signed limbs: for factors of at most `m` and `n` units in size, `m n + m' n' ≤ 128`,
the columns are at most `2^127 - 2^70` in size, the hypothesis of `chainCarry_nine_bound`. -/
theorem nine_signed_columns {a b c d : ℕ → ℤ} {m n m' n' : ℕ}
    (ha : ∀ i < 9, |a i| ≤ m * unit9 i) (hb : ∀ i < 9, |b i| ≤ n * unit9 i)
    (hc : ∀ i < 9, |c i| ≤ m' * unit9 i) (hd : ∀ i < 9, |d i| ≤ n' * unit9 i)
    (h : m * n + m' * n' ≤ 128) {k : ℕ} (hk : k < 9) :
    |mixMul 521 9 a b k + mixMul 521 9 c d k| ≤ 2 ^ 127 - 2 ^ 70 := by
  have hB : ∀ k < 9, 0 ≤ mixMul 521 9 unit9 unit9 k ∧
      128 * mixMul 521 9 unit9 unit9 k ≤ 2 ^ 127 - 2 ^ 70 := by decide +kernel
  have h1 := abs_mixMul_le (N := 521) ha hb k
  have h2 := abs_mixMul_le (N := 521) hc hd k
  rw [mixMul_smul] at h1 h2
  have h3 : ((m : ℤ) * n + m' * n') * mixMul 521 9 unit9 unit9 k ≤ 128 * mixMul 521 9 unit9 unit9 k :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) (hB k hk).1
  have := abs_add_le (mixMul 521 9 a b k) (mixMul 521 9 c d k)
  have := (hB k hk).2
  linarith

/-- For nine limbs the mixed-radix product is the product with `t^9 = 2`, so the Toeplitz form applies. -/
theorem mixMul_nine (a b : ℕ → ℤ) {k : ℕ} (hk : k < 9) : mixMul 521 9 a b k = wrapMul 2 9 a b k := by
  have h : ∀ i < 9, mixIdx 521 9 i = i := fun i hi => (mix521_9_18.1 i hi).2
  rw [← wrapMul_eq_mixMul (by norm_num) (fun i hi => by rw [h i hi]) (fun i hi => by rw [h i hi]) hk,
    h k hk]

/-- The biased limbs 3, 3, 3, 2, 2, 2, 1, 1, 1 in units of the limbs' widths. -/
def staircase (i : ℕ) : ℤ := 3 - i / 3

/-- STATUS: Adding `p`, written as biased limbs, to an element of magnitude 1 whose limbs 3 to 8 are below
`2^w` (as `closeCarry` leaves them; magnitude 1 alone is not enough) gives limbs in `[0, 2^61)` whose
differences three slots apart are non-negative, so the vector's side of the 54-product form is unsigned. -/
theorem staircase_nine {x : ℕ → ℤ} (h0 : Mag 9 unit9 1 x)
    (h1 : ∀ i, 3 ≤ i → i < 9 → x i < 2 ^ mixWidth 521 9 i) :
    let y := fun i => x i + (staircase i * 2 ^ mixWidth 521 9 i - staircase (if i = 0 then 8 else i - 1))
    mixVal 521 9 y ≡ mixVal 521 9 x [ZMOD 2 ^ 521 - 1] ∧ (∀ i < 6, y (i + 3) ≤ y i) ∧
      ∀ i < 9, 0 ≤ y i ∧ y i < 2 ^ 61 := by
  have w : ∀ i < 9, mixWidth 521 9 i = if i = 8 then 57 else 58 := by decide
  refine ⟨mix_raise (by norm_num) staircase x, fun i hi => ?_, fun i hi => ?_⟩
  · have a := (h0 i (by omega)).1
    have b := h1 (i + 3) (by omega) (by omega)
    clear h0 h1
    interval_cases i <;> simp [staircase, w] at * <;> omega
  · have a := h0 i hi
    clear h0 h1
    interval_cases i <;> simp [staircase, unit9, w] at * <;> omega

/-- STATUS: Scaled operands: a column computed `2^s` times too large has the carry of a radix
`2^(64 - s)` in its high word, and the limb in its low word shifted by `s` (58 bits: `s = 6`). -/
theorem scaled_column {s : ℕ} (hs : s ≤ 64) (C : ℤ) :
    2 ^ s * C / 2 ^ 64 = C / 2 ^ (64 - s) ∧ 2 ^ s * C % 2 ^ 64 / 2 ^ s = C % 2 ^ (64 - s) := by
  have e : (2 : ℤ) ^ 64 = 2 ^ s * 2 ^ (64 - s) := by rw [← pow_add, Nat.add_sub_cancel' hs]
  rw [e, Int.mul_ediv_mul_of_pos _ _ (by positivity), Int.mul_emod_mul_of_pos _ _ (by positivity),
    Int.mul_ediv_cancel_left _ (by positivity)]
  exact ⟨rfl, rfl⟩

/-- STATUS: Carrying without a chain: every column is cut in three pieces, which go to limbs `k`,
`k + 1` and `k + 2` (times `c` where they wrap). -/
theorem threePiece_modEq {w : ℕ} (hL : 2 ≤ L) {c m : ℤ} (hc : 2 ^ (w * L) ≡ c [ZMOD m]) (x : ℕ → ℤ) :
    valAt L (fun i => w * i) (threePiece c L w x) ≡ valAt L (fun i => w * i) x [ZMOD m] := by
  have := modEq_move (uniformLayout w) (by omega : 0 < L) hc x fun i =>
    x i / 2 ^ w + if i = 0 then c * (x (L - 1) / 2 ^ w / 2 ^ w) else x (i - 1) / 2 ^ w / 2 ^ w
  refine (valAt_congr fun i _ => ?_) ▸ this
  simp only [threePiece, emod_two_pow]
  have h1 : L - 1 ≠ 0 := by omega
  rcases i with _ | _ | i <;> simp [h1, Nat.sub_sub] <;> ring

/-! ## Conversions -/

/-- STATUS: Cutting a number at the limb positions gives limbs with its value modulo `2^(e L)`. -/
theorem valAt_cut {e w : ℕ → ℕ} (H : Layout e w) (x : ℤ) (L : ℕ) :
    valAt L e (fun i => x / 2 ^ e i % 2 ^ w i) = x % 2 ^ e L := by
  induction L with
  | zero => simp [valAt, sumTo, H.zero]
  | succ n ih =>
    rw [valAt_succ, ih, H.succ, pow_add, emod_two_pow, emod_two_pow, Int.emod_def,
      ← Int.ediv_ediv_of_nonneg (by positivity)]
    ring

/-- STATUS: Modulo `2^N - 1` positions count modulo `N`, so a factor `2^k` is a rotation of the bits. -/
theorem two_pow_mod (N q : ℕ) : (2 : ℤ) ^ q ≡ 2 ^ (q % N) [ZMOD 2 ^ N - 1] := by
  conv_lhs => rw [← Nat.div_add_mod q N, pow_add, pow_mul]
  have : ((2 : ℤ) ^ N) ^ (q / N) ≡ 1 ^ (q / N) [ZMOD 2 ^ N - 1] :=
    (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩ : (2 : ℤ) ^ N ≡ 1 [ZMOD 2 ^ N - 1]).pow _
  simpa using this.mul_right (2 ^ (q % N))

/-- STATUS: A new limb boundary by two multiply-adds: bits `s` to `s + 51` of two 52-bit limbs. -/
theorem relimb_by_madd {a b s : ℕ} (ha : a < 2 ^ 52) (h0 : 0 < s) (hs : s ≤ 52) :
    hi52 a (2 ^ (52 - s)) + lo52 b (2 ^ (52 - s)) = (a + 2 ^ 52 * b) / 2 ^ s % 2 ^ 52 := by
  have e : 2 ^ 52 = 2 ^ s * 2 ^ (52 - s) := by rw [← pow_add, Nat.add_sub_cancel' hs]
  have hlt : 2 ^ (52 - s) < 2 ^ 52 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h1 : hi52 a (2 ^ (52 - s)) = a / 2 ^ s := by
    rw [hi52, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hlt]
    conv_lhs => rw [e]
    rw [Nat.mul_div_mul_right _ _ (by positivity)]
  have h2 : lo52 b (2 ^ (52 - s)) = b % 2 ^ s * 2 ^ (52 - s) := by
    rw [lo52, ← Nat.mul_mod]
    conv_lhs => rw [e]
    rw [Nat.mul_mod_mul_right]
  have h3 : a / 2 ^ s < 2 ^ (52 - s) := Nat.div_lt_of_lt_mul (e ▸ ha)
  have h4 : (a + 2 ^ 52 * b) / 2 ^ s = a / 2 ^ s + 2 ^ (52 - s) * b := by
    conv_lhs => rw [e, mul_assoc]
    rw [Nat.add_mul_div_left _ _ (by positivity)]
  rw [h1, h2, h4]
  conv_rhs => rw [e, mul_comm (2 ^ s), Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h3, zero_add]
  ring

/-! ## Linear steps on the multiply-adder -/

/-- STATUS: A low multiply-add by `2^s` joins a sum of high halves exactly while it is below
`2^(52 - s)`. -/
theorem join_by_lo52 {H s : ℕ} (hs : s < 52) (h : H < 2 ^ (52 - s)) : lo52 H (2 ^ s) = H * 2 ^ s := by
  have := shift_by_lo52 H hs
  rwa [Nat.div_eq_of_lt h, mul_zero, add_zero] at this

/-- STATUS: A low multiply-add by `2^52 - k` subtracts `k a` modulo `2^52`; it adds `2^52 - k a`
exactly if `0 < k a ≤ 2^52` (and 0, not `2^52`, for `a = 0`). -/
theorem sub_by_lo52 {k : ℕ} (hk : k ≤ 2 ^ 52) (a : ℕ) :
    (lo52 a (2 ^ 52 - k) + k * a) % 2 ^ 52 = 0 ∧
    (0 < k * a → k * a ≤ 2 ^ 52 → lo52 a (2 ^ 52 - k) = 2 ^ 52 - k * a) := by
  have h : (lo52 a (2 ^ 52 - k) + k * a) % 2 ^ 52 = 0 := by
    rw [lo52, ← Nat.mul_mod, Nat.mod_add_mod, mul_comm k, ← mul_add, Nat.sub_add_cancel hk,
      Nat.mul_mod_left]
  have := lo52_lt a (2 ^ 52 - k)
  exact ⟨h, fun _ _ => by omega⟩

/-! ## Guessed carries -/

/-- STATUS: A carry taken from a column without what comes into it from below is right exactly if the
column's low part and the incoming carry don't reach `2^w`, which can be tested afterwards. -/
theorem guess_right_iff (x : ℤ) {c : ℤ} (hc : 0 ≤ c) (w : ℕ) :
    (x + c) / 2 ^ w = x / 2 ^ w ↔ x % 2 ^ w + c < 2 ^ w := by
  have hp : (0 : ℤ) < 2 ^ w := by positivity
  have e : (x + c) / 2 ^ w = (x % 2 ^ w + c) / 2 ^ w + x / 2 ^ w := by
    rw [← Int.add_mul_ediv_right _ _ hp.ne', emod_two_pow]; congr 1; ring
  have h0 := Int.emod_nonneg x hp.ne'
  rw [e, add_eq_right]
  exact ⟨fun h => by
    have := Int.lt_ediv_add_one_mul_self (x % 2 ^ w + c) hp
    rwa [h, zero_add, one_mul] at this, fun h => Int.ediv_eq_zero_of_lt (by omega) h⟩

/-- STATUS: For the columns of a product of ten limbs, one full carry chain from the top column's own quotient is
exact unless that column's low 53 bits are within 36 of `2^53`. -/
theorem ten_one_chain {x : ℕ → ℤ} (h : ∀ k < 10, 0 ≤ x k ∧ x k ≤ (2 * k + 21) * (2 ^ 52 - 1))
    (h9 : x 9 % 2 ^ 53 + 36 < 2 ^ 53) :
    valAt 10 (fun i => 52 * i) (ripple tenWidth x (x 9 / 2 ^ 53))
      ≡ valAt 10 (fun i => 52 * i) x [ZMOD 2 ^ 521 - 1] := by
  have hg : 0 ≤ x 9 / 2 ^ 53 ∧ x 9 / 2 ^ 53 ≤ 19 := by have := h 9 (by norm_num); omega
  have lo : 0 ≤ rippleIn tenWidth x (x 9 / 2 ^ 53) 9 :=
    (rippleIn_zero (w := tenWidth) 9).ge.trans (rippleIn_mono hg.1 fun i hi => (h i (by omega)).1)
  have hi : rippleIn tenWidth x (x 9 / 2 ^ 53) 9 ≤ 36 :=
    (rippleIn_mono hg.2 fun i hi => (h i (by omega)).2).trans (by decide +kernel)
  have e := tenLayout_aux x (x 9 / 2 ^ 53)
  have q : rippleIn tenWidth x (x 9 / 2 ^ 53) 10 = x 9 / 2 ^ 53 :=
    (guess_right_iff (x 9) lo 53).2 (by omega)
  rw [q] at e
  exact Int.modEq_iff_dvd.2 ⟨x 9 / 2 ^ 53, by linear_combination -e⟩

end NistP.Limbs
