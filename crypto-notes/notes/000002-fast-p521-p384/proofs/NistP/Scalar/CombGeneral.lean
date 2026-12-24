import NistP.Scalar.RecodeSigned

/-!
# Why most additions of a comb are not exceptional

The checker treats each schedule by computation.  The lemmas here explain the common cases, as long
as the sums stay below `n` or `2 n` in size; the last additions need the exact search.
For a comb with one table, Agievich (ePrint 2026/1881, section 2) shows that only the last addition
can be exceptional.  Bos, Costello, Longa and Naehrig (ePrint
2014/130) use additions made complete by masks instead.
A set of bit positions is a bit mask `M`, and `sval H M` is the sum of `±2 ^ i` over it.
-/
namespace NistP
open Finset

/-- STATUS: For odd `n`, two sums over disjoint nonempty sets of bit positions that do not contain position 0,
of total size below `2 n`, are nonzero and neither equal nor opposite modulo `n`. -/
theorem addOkZ_sval_of_even {n M₁ M₂ : ℕ} (hn : n % 2 = 1) (H : ℕ) (hd : M₁ &&& M₂ = 0)
    (h₁ : M₁ ≠ 0) (h₂ : M₂ ≠ 0) (e₁ : M₁ % 2 = 0) (e₂ : M₂ % 2 = 0) (h : M₁ + M₂ < 2 * n) :
    AddOkZ n (sval H M₁) (sval H M₂) := by
  obtain ⟨a, rfl⟩ : ∃ a, M₁ = 2 ^ 1 * a := ⟨M₁ / 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, M₂ = 2 ^ 1 * b := ⟨M₂ / 2, by omega⟩
  rw [sval_pow_mul, sval_pow_mul]
  refine (addOkZ_sval_of_disjoint _ ?_ (by omega) (by omega) (by omega)).two_pow_mul hn 1
  have := congrArg (· / 2) hd
  simpa [Nat.and_div_two] using this

private theorem sval_split (H M q : ℕ) :
    sval H M = sval H (M % 2 ^ q) + 2 ^ q * sval (H >>> q) (M / 2 ^ q) := by
  rw [← sval_pow_mul, ← sval_add (and_mul_pow_eq_zero (Nat.mod_lt _ (by positivity)) _),
    Nat.mod_add_div]

/-! In a column `(R + A) + (R + B)` the sums `R` and `A` share weights; a table outside the pair `A`
gives `R` a place of its own. -/

/-- STATUS: A lone bit position.  If position `q` belongs to `M₁` and not to `M₂`, and all positions of both sets below
`q` weigh less than `2 ^ q` together, `M₂` is not empty and the total size is below `n`, then the
two sums, whatever their signs, are nonzero and neither equal nor opposite modulo `n`. -/
theorem addOkZ_sval_of_lone {n M₁ M₂ q : ℕ} (H₁ H₂ : ℕ) (h₁ : M₁.testBit q = true)
    (h₂ : M₂.testBit q = false) (hlow : M₁ % 2 ^ q + M₂ % 2 ^ q < 2 ^ q) (h0 : M₂ ≠ 0)
    (h : M₁ + M₂ < n) : AddOkZ n (sval H₁ M₁) (sval H₂ M₂) := by
  have a₁ := abs_sval_le H₁ M₁
  have a₂ := abs_sval_le H₂ M₂
  have hne : ∀ s : ℤ, s = 1 ∨ s = -1 → sval H₁ M₁ ≠ s * sval H₂ M₂ := by
    intro s hs e
    rw [sval_split H₁ M₁ q, sval_split H₂ M₂ q] at e
    have b₁ := abs_le.1 (abs_sval_le H₁ (M₁ % 2 ^ q))
    have b₂ := abs_le.1 (abs_sval_le H₂ (M₂ % 2 ^ q))
    rw [Nat.testBit_eq_decide_div_mod_eq] at h₁ h₂
    have o₁ := sval_odd (H₁ >>> q) (M := M₁ / 2 ^ q) (by simpa using h₁)
    have o₂ : sval (H₂ >>> q) (M₂ / 2 ^ q) % 2 = 0 := by
      have : M₂ / 2 ^ q % 2 = 0 := by simpa using h₂
      rw [sval]; omega
    have hq : ((M₁ % 2 ^ q : ℕ) : ℤ) + (M₂ % 2 ^ q : ℕ) < 2 ^ q := by exact_mod_cast hlow
    have hp : (0 : ℤ) < 2 ^ q := by positivity
    generalize sval (H₁ >>> q) (M₁ / 2 ^ q) = u at *
    generalize sval (H₂ >>> q) (M₂ / 2 ^ q) = v at *
    generalize (2 : ℤ) ^ q = w at *
    rcases hs with rfl | rfl
    · rcases lt_or_gt_of_ne (show u - v ≠ 0 by omega) with h | h <;> nlinarith
    · rcases lt_or_gt_of_ne (show u + v ≠ 0 by omega) with h | h <;> nlinarith
  exact addOkZ_of_small (sval_ne_zero _ (by rintro rfl; simp at h₁)) (sval_ne_zero _ h0)
    (by simpa using hne 1 (.inl rfl)) (by simpa using hne (-1) (.inr rfl))
    (by have : ((M₁ + M₂ : ℕ) : ℤ) < n := by exact_mod_cast h
        push_cast at this; omega)

/-! In a join of `W` lanes the difference of the sum so far and the next lane's sum has small even
digits in base `2 ^ W`.  It can be `0`; offsets in the tables that differ by `2 ^ W` move the
exceptional value to `-2 ^ W` (as integers, which suffices while the sizes stay below `n`). -/

/-- STATUS: An integer with even digits in base `2 ^ W`, the lowest of size below `2 ^ W`, is not
`-2 ^ W`. -/
theorem offset_join {W U : ℕ} {d : ℕ → ℤ} (he : ∀ t, d t % 2 = 0) (hs : |d 0| < 2 ^ W) :
    ∑ t ∈ range U, d t * (2 ^ W) ^ t ≠ -2 ^ W := by
  intro e
  have hp : (0 : ℤ) < 2 ^ W := by positivity
  rcases U with _ | U
  · simp at e
  rw [sum_range_succ'] at e
  have h2 : ∑ t ∈ range U, d (t + 1) * (2 ^ W) ^ (t + 1) =
      2 ^ W * ∑ t ∈ range U, d (t + 1) * (2 ^ W) ^ t := by
    rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
  have h3 : (2 : ℤ) ∣ ∑ t ∈ range U, d (t + 1) * (2 ^ W) ^ t :=
    dvd_sum fun t _ => Dvd.dvd.mul_right (Int.dvd_of_emod_eq_zero (he _)) _
  obtain ⟨c, hc⟩ := h3
  rw [h2, hc, pow_zero, mul_one] at e
  rw [abs_lt] at hs
  rcases lt_or_gt_of_ne (show 2 * c + 1 ≠ 0 by omega) with h | h <;> nlinarith

example : AddOkZ 101 (sval 5 0b1101) (sval 3 0b10001) :=
  addOkZ_sval_of_lone (q := 2) _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

end NistP
