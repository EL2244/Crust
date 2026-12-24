import NistP.Field.Bounds
import NistP.Field.Reduce384Words

/-!
# Further facts on scalar products and reductions
-/
namespace NistP.Limbs
open Finset

set_option exponentiation.threshold 600

/-- The correction for the entry in row `i` and column `j` of a Toeplitz matrix of size `n`, when the row's sum is
multiplied by the piece of `x` on the anti-diagonal. -/
def shareTerm (T : ℤ → ℤ) (n : ℕ) (x : ℕ → ℤ) (i j : ℕ) : ℤ := T (i - j) * (x j - x (n - 1 - i))

/-- STATUS: A Toeplitz matrix-vector product of any size `n`: each row is one product with the row's sum plus
corrections, which vanish on the anti-diagonal and are opposite for entries that mirror each other across it. So
`n` products and one for each entry above the anti-diagonal suffice, `n (n + 1) / 2` in all. -/
theorem toep_share (T : ℤ → ℤ) (n : ℕ) (x : ℕ → ℤ) :
    (∀ i : ℕ, toep T n x i = (∑ j ∈ range n, T (i - j)) * x (n - 1 - i) + ∑ j ∈ range n, shareTerm T n x i j) ∧
    (∀ i, shareTerm T n x i (n - 1 - i) = 0) ∧
    (∀ i < n, ∀ j < n, shareTerm T n x (n - 1 - j) (n - 1 - i) = -shareTerm T n x i j) ∧
    2 * (n + ∑ i ∈ range n, ((range n).filter fun j => i + j + 1 < n).card) = n * (n + 1) := by
  refine ⟨fun i => ?_, fun i => by simp [shareTerm], fun i hi j hj => ?_, ?_⟩
  · rw [toep, sumTo_eq, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [shareTerm]; ring
  · rw [shareTerm, shareTerm, show n - 1 - (n - 1 - j) = j by omega,
      show ((n - 1 - j : ℕ) : ℤ) - (n - 1 - i : ℕ) = i - j by omega]
    ring
  · have e : ∑ i ∈ range n, ((range n).filter fun j => i + j + 1 < n).card = ∑ i ∈ range n, (n - 1 - i) :=
      sum_congr rfl fun i _ => by
        rw [← card_range (n - 1 - i)]; congr 1; ext j; simp; omega
    rw [e, sum_range_reflect (fun i => i) n]
    have := sum_range_id_mul_two n
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel] at this; nlinarith

/-- STATUS: In the matrix operand of the 54-product form, the sums `w l = d (l - 3) + d l + d (l + 3)` of diagonals
have `w l = w (l + 3) + a (l + 6)` for `-5 ≤ l < 3`: eight of the eleven take one addition each. -/
theorem diag_sums (a : ℕ → ℤ) {l : ℤ} (h0 : -5 ≤ l) (h1 : l < 3) :
    let d := wrapDiag 2 9 a
    let w := fun l => d (l - 3) + d l + d (l + 3)
    w l = w (l + 3) + a (l + 6).toNat := by
  interval_cases l <;> simp [wrapDiag] <;> ring

/-- STATUS: Eight signed limbs (P-384 in radix `2^48`), one level of Karatsuba: if the limbs of the factors are at most
`A` and `B` in size with `A B ≤ 2^107`, every column is at most `2^110` in size, so `2^16` times it fits two signed words. -/
theorem karaMul_eight_fits {σ A B : ℤ} (hσ : σ = 1 ∨ σ = -1) {a b : ℕ → ℤ} (ha : ∀ i < 8, |a i| ≤ A)
    (hb : ∀ i < 8, |b i| ≤ B) (h : A * B ≤ 2 ^ 107) {k : ℕ} (hk : k < 15) :
    |karaMul σ 4 a b k| ≤ 2 ^ 110 ∧ |2 ^ 16 * karaMul σ 4 a b k| < 2 ^ 127 := by
  have h0 : 0 ≤ A * B := mul_nonneg ((abs_nonneg _).trans (ha 0 (by norm_num))) ((abs_nonneg _).trans (hb 0 (by norm_num)))
  have h1 := abs_schoolMul_le (A := fun _ => A) (B := fun _ => B) ha hb k
  have h2 : schoolMul 8 (fun _ => A) (fun _ => B) k ≤ 8 * (A * B) := by
    interval_cases k <;> simp [schoolMul, sumTo] <;> linarith
  rw [karaMul_eight hσ a b hk, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2 ^ 16)]
  constructor <;> linarith

/-- STATUS: `-1` is not a power of 2 modulo `2^521 - 1`. -/
theorem two_pow_ne_neg_one (k : ℕ) : (2 ^ k + 1) % (2 ^ 521 - 1) ≠ 0 := by
  have h : ∀ r < 521, (2 ^ r + 1) % (2 ^ 521 - 1) ≠ 0 := by decide +kernel
  have e : 2 ^ k ≡ 2 ^ (k % 521) [MOD 2 ^ 521 - 1] := by
    conv_lhs => rw [← Nat.div_add_mod k 521, pow_add, pow_mul]
    have : (2 ^ 521) ^ (k / 521) ≡ 1 ^ (k / 521) [MOD 2 ^ 521 - 1] := Nat.ModEq.pow _ (by decide +kernel)
    simpa using this.mul_right (2 ^ (k % 521))
  rw [show (2 ^ k + 1) % (2 ^ 521 - 1) = _ from e.add_right 1]
  exact h _ (Nat.mod_lt _ (by norm_num))

/-- STATUS: P-384: the sum of six words with themselves, less `p` under the carry, is congruent to `2 a` exactly if
`2 a < 2^384 + p`. It fails for the top `(δ - 1) / 2 = 2^127 + 2^95 - 2^31` values of six words. -/
theorem addLazy384_double {a : List Word} (ha : a.length = 6) :
    (wval (addLazy384 a a) ≡ 2 * wval a [MOD params384.p] ↔ 2 * wval a < 2 ^ 384 + params384.p) ∧
    (2 * wval a < 2 ^ 384 + params384.p ↔ wval a + (2 ^ 127 + 2 ^ 95 - 2 ^ 31) < 2 ^ 384) := by
  have h1 := addW_spec false (a := a) (b := a) rfl
  have hl := (length_addW false (a := a) (b := a) rfl).trans ha
  simp only [addLazy384]
  have h0 := wval_lt a
  generalize addW a a false = r at *
  have h2 := subW_spec (a := r.1) (b := pWhere384 (maskOf r.2)) false hl
  have h3 := wval_lt (subW r.1 (pWhere384 (maskOf r.2)) false).1
  have h4 := wval_lt r.1
  rw [length_subW _ hl, hl] at h3
  rw [wval_pWhere384, hl] at h2
  rw [hl] at h4
  rw [ha] at h0 h1
  generalize subW r.1 (pWhere384 (maskOf r.2)) false = s at *
  have hp := p384_add_delta
  have hd : delta384 = 2 ^ 128 + 2 ^ 96 - 2 ^ 32 + 1 := rfl
  have := s.2.toNat_le
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, by omega⟩
  · by_contra hn
    have e : 2 * wval a = wval s.1 + (2 ^ 384 + params384.p) := by
      cases hr : r.2 <;> simp only [hr, Bool.toNat_true, Bool.toNat_false] at h1 h2 <;> omega
    rw [e] at h
    exact absurd ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).1 h) (by rw [Nat.add_sub_cancel_left]; decide +kernel)
  · have e : 2 * wval a = wval s.1 + r.2.toNat * params384.p := by
      cases hr : r.2 <;> simp only [hr, Bool.toNat_true, Bool.toNat_false] at h1 h2 ⊢ <;> omega
    rw [e]
    exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).2 (by rw [Nat.add_sub_cancel_left]; exact dvd_mul_left _ _)

end NistP.Limbs
