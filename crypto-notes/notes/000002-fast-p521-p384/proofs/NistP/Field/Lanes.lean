import NistP.Field.Fma
import NistP.Spec.Params

/-!
# Identities behind the vector layouts

The room of a chained column in floating point, the squaring in halves for square roots, the carries
of eleven limbs in three registers, the folds on limbs of 28 and 24 bits, a column known modulo `2^64`
and approximately, and eighth roots of 2.
-/
namespace NistP.Limbs

local notation "p384" => (params384.p : ℤ)
local notation "p521" => (params521.p : ℤ)

/-! ## Chained columns -/

/-- STATUS: the two conditions of `fmaChain_nearest` for `n` products of size `S` force `n² S ≤ 2^105`,
whatever the grid `u`. -/
theorem chain_room {n S u : ℚ} (hn : 0 ≤ n) (hu : 0 ≤ u) (hsum : n * S + n * (u / 2) ≤ 2 ^ 51 * u)
    (hroom : n * (u / 2) ≤ 2 ^ 53) : n ^ 2 * S ≤ 2 ^ 105 := by
  have h1 : n * (n * S) ≤ n * (2 ^ 51 * u) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hn hu]) hn
  nlinarith

/-- STATUS: for centred limbs of 52 bits, up to `2^51 - 1` in size, these conditions hold for two
products at most. -/
theorem chain_room_52 {n : ℕ} {u : ℚ} (hu : 0 ≤ u)
    (hsum : n * (2 ^ 51 - 1) ^ 2 + n * (u / 2) ≤ 2 ^ 51 * u) (hroom : n * (u / 2) ≤ 2 ^ 53) : n ≤ 2 := by
  have h := chain_room (Nat.cast_nonneg n) hu hsum hroom
  by_contra hn
  have : (3 : ℚ) ≤ n := by exact_mod_cast not_le.1 hn
  nlinarith

/-- Ten products of positive limbs below `2^51`. -/
def tenProducts : List ℚ :=
  List.replicate 9 ((2 ^ 51 - 2167711775921) * (2 ^ 51 - 297181967365)) ++
    [(2 ^ 51 - 2167711775921) * (2 ^ 51 - 332837407834)]

/-- STATUS: bits are in fact lost. This column of ten products of centred 52-bit limbs, chained in round
to nearest even from `K = 1.5 · 2^(52+g)`, comes out wrong for every `g < 128`. -/
theorem ten_limbs_lose : ∀ g : ℕ, g < 128 →
    let K : ℚ := 3 * 2 ^ 51 * 2 ^ g
    let r := fmaChain rne K 0 tenProducts
    r.1 - K + r.2 ≠ tenProducts.sum := by decide +kernel

/-! ## P-521 -/

/-- STATUS: twice the square of `A + 2^260 B`, from the halves. -/
theorem square_halves (A B : ℤ) :
    2 * (A + 2 ^ 260 * B) ^ 2 ≡ 2 * A ^ 2 + B ^ 2 + 4 * A * B * 2 ^ 260 [ZMOD 2 ^ 521 - 1] :=
  (Int.modEq_iff_dvd.2 ⟨B ^ 2, by
    rw [show (2 : ℤ) ^ 521 = 2 * (2 ^ 260) ^ 2 by decide +kernel]; generalize (2 : ℤ) ^ 260 = t; ring⟩).symm

/-- `n` steps `x ↦ 2 x²` give `2^(2^n - 1) x^(2^n)`. -/
theorem iterate_two_sq {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (fun y => 2 * y ^ 2)^[n] x = 2 ^ (2 ^ n - 1) * x ^ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 2 ^ (n + 1) - 1 = (2 ^ n - 1) * 2 + 1 := by
      have := Nat.one_le_two_pow (n := n); omega
    rw [Function.iterate_succ_apply', ih, h, pow_succ 2 n, pow_mul x, pow_add, pow_mul]; ring

/-- STATUS: where `2^521 = 1`, the 519 steps `x ↦ 2 x²` of a square root leave the factor `2^260`, which
`2^261` removes. -/
theorem root_steps {R : Type*} [CommRing R] (h : (2 : R) ^ 521 = 1) (x : R) :
    2 ^ 261 * (fun y => 2 * y ^ 2)^[519] x = x ^ 2 ^ 519 := by
  have e : 261 + (2 ^ 519 - 1) = 521 * ((2 ^ 519 + 260) / 521) := by decide +kernel
  rw [iterate_two_sq, ← mul_assoc, ← pow_add, e, pow_mul, h, one_pow, one_mul]

/-- STATUS: eleven limbs, limb `i` with exponent `f = 7 i mod 11` in lane `l` of register `v`,
`f = 10 - 4 v - l`. The limb above has exponent `f + 7 mod 11`. From `f ≥ 4` this is the same lane of the next
register; the carries of `f = 3, 2, 1, 0`, four neighbours, go to the four lanes of register 0. -/
theorem carries_eleven :
    (∀ i < 11, 7 * ((i + 1) % 11) % 11 = (7 * i % 11 + 7) % 11) ∧
    (∀ v < 3, ∀ l < 4, 4 * v + l + 4 ≤ 10 → (10 - 4 * v - l + 7) % 11 = 10 - 4 * (v + 1) - l) ∧
    ∀ l < 4, (3 - l + 7) % 11 = 10 - l := by decide

/-! ## P-384 -/

/-- STATUS: limbs of 28 bits, `x = 2^28`. A low column `c` is cleared by Montgomery's method: it equals its
carry one column up and `c mod x` times terms at columns 1, 3, 4 and 13 above it. A high column is folded by
terms at columns 14, 13, 11 and 10 below it. -/
theorem both_ends_28 (c : ℤ) :
    let x : ℤ := 2 ^ 28
    c ≡ c / x * x + c % x * (2 ^ 4 * x - 2 ^ 12 * x ^ 3 - 2 ^ 16 * x ^ 4 + 2 ^ 20 * x ^ 13) [ZMOD p384] ∧
    c * x ^ 14 ≡ c * (2 ^ 8 - 2 ^ 12 * x + 2 ^ 20 * x ^ 3 + 2 ^ 24 * x ^ 4) [ZMOD p384] := by
  intro x
  have h1 : 2 ^ 4 * x - 2 ^ 12 * x ^ 3 - 2 ^ 16 * x ^ 4 + 2 ^ 20 * x ^ 13 = p384 + 1 := by decide +kernel
  have h2 : x ^ 14 ≡ 2 ^ 8 - 2 ^ 12 * x + 2 ^ 20 * x ^ 3 + 2 ^ 24 * x ^ 4 [ZMOD p384] := by
    unfold Int.ModEq; decide +kernel
  refine ⟨Int.modEq_iff_dvd.2 ⟨c % x, ?_⟩, h2.mul_left c⟩
  rw [h1]; linear_combination Int.ediv_mul_add_emod c x

/-- STATUS: limbs of 24 bits, `x = 2^24`: `x^16 ≡ 1 + x^4 + 2^8 x (x^4 - 1)`. -/
theorem p384_radix24 :
    ((2 : ℤ) ^ 24) ^ 16 ≡ 1 + (2 ^ 24) ^ 4 + 2 ^ 8 * 2 ^ 24 * ((2 ^ 24) ^ 4 - 1) [ZMOD p384] := by
  unfold Int.ModEq; decide +kernel

/-- STATUS: 2 has an eighth root modulo the prime of P-384. -/
theorem eighth_root_384 : ∃ γ : ℕ, γ ^ 8 % params384.p = 2 :=
  ⟨0x8df6a230633aff7b85c42f684f2f20006e743f43d492d9281f48658cb7c66649a217c8287da8f82a7c0423463b8bba6b, by decide +kernel⟩

/-! ## A column summed twice -/

/-- The rounded upper word of twice a product (`sqrdmulh` on 64-bit words, where it does not saturate). -/
def upperTwice (a b : ℤ) : ℤ := (2 * a * b + 2 ^ 63) / 2 ^ 64

/-- STATUS: the sum `q` of the rounded upper words of `n` doubled products is within `n / 2` of
`∑ 2 a b / 2^64`. -/
theorem upperTwice_sum (l : List (ℤ × ℤ)) :
    |(l.map fun t => 2 * t.1 * t.2).sum - 2 ^ 64 * (l.map fun t => upperTwice t.1 t.2).sum|
      ≤ (l.length : ℤ) * 2 ^ 63 := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, upperTwice] at ih ⊢
    generalize 2 * t.1 * t.2 = y at *
    rw [abs_le] at ih ⊢
    push_cast at ih ⊢; omega

/-- STATUS: a column `c` known modulo `2^64` as `L`, and an estimate `q` with `c - 2^k q` in the range of a
signed word: the signed word `L - 2^k q`, computed modulo `2^64`, is `c - 2^k q`. -/
theorem column_twice {c L q : ℤ} {k : ℕ} (hL : L ≡ c [ZMOD 2 ^ 64]) (h0 : -2 ^ 63 ≤ c - 2 ^ k * q)
    (h1 : c - 2 ^ k * q < 2 ^ 63) : (L - 2 ^ k * q).bmod (2 ^ 64) = c - 2 ^ k * q := by
  unfold Int.ModEq at hL
  generalize 2 ^ k * q = y at *
  rw [Int.bmod_def]; push_cast; omega

/-! ## The factors of `y^8 - 2` over the reals -/

/-- STATUS: with `q^8 = 2` and `s² = 2`, `y^8 - 2` is a product of two linear and three quadratic factors.
For real `q ≠ 0` the quadratics have the negative discriminants `-4 q²`, `-2 q²` and `-2 q²`. -/
theorem eighth_split {R : Type*} [CommRing R] {q s : R} (hq : q ^ 8 = 2) (hs : s ^ 2 = 2) (y : R) :
    y ^ 8 - 2 = (y - q) * (y + q) * (y ^ 2 + q ^ 2) * (y ^ 2 - s * q * y + q ^ 2) * (y ^ 2 + s * q * y + q ^ 2) ∧
    (s * q) ^ 2 - 4 * q ^ 2 = -2 * q ^ 2 :=
  ⟨by linear_combination hq + (y ^ 4 - q ^ 4) * q ^ 2 * y ^ 2 * hs, by linear_combination q ^ 2 * hs⟩

end NistP.Limbs
