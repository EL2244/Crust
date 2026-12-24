import Gyre.Circuit.Statement
/-! # Facts on F_q that Gyre's field code relies on

Here `q - 1 = 2^13 · 1023`, and `3` divides `1023`. A value is a square exactly if its power `(q - 1)/2` is not `-1`,
and a nonzero value is a cube exactly if its power `(q - 1)/3` is 1. The code finds square roots by the method of Tonelli
and Shanks, with `c = 10^1023`, which has order `2^13` since 10 is not a square. `Circuit.root` is the root in
`[0, (q - 1)/2]`. -/
namespace Refine.Gyre
open Common

instance primeQ : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩

theorem one_ne_neg_one : (1 : Fq) ≠ -1 := by decide

/-- Fermat's little theorem, with the exponent written out. -/
theorem fermat {g : Fq} (h : g ≠ 0) : g ^ 8380416 = 1 := ZMod.pow_card_sub_one_eq_one h

/-- Euler's criterion, in the form that the code tests: a value is no square exactly if its power `(q - 1)/2` is `-1`. -/
theorem nonResidue_iff (g : Fq) : ¬ IsSquare g ↔ g ^ ((q - 1) / 2) = -1 := by
  have e : (q - 1) / 2 = q / 2 := by norm_num [q]
  rw [e]
  rcases eq_or_ne g 0 with rfl | h
  · rw [zero_pow (by norm_num [q])]
    exact iff_of_false (not_not.2 ⟨0, by simp⟩) (by decide)
  · rw [ZMod.euler_criterion q h]
    rcases ZMod.pow_div_two_eq_neg_one_or_one q h with h1 | h1 <;> rw [h1]
    · exact iff_of_false (not_not.2 rfl) one_ne_neg_one
    · exact iff_of_true one_ne_neg_one.symm rfl

/-- A nonzero value is a cube exactly if its power `(q - 1)/3` is 1. -/
theorem cube_iff {g : Fq} (h : g ≠ 0) : (∃ s, s ^ 3 = g) ↔ g ^ ((q - 1) / 3) = 1 := by
  have e : (q - 1) / 3 = 2793472 := by norm_num [q]
  rw [e]
  constructor
  · rintro ⟨s, rfl⟩
    rw [← pow_mul]
    exact fermat fun hs => h (by rw [hs]; simp)
  · intro hg
    obtain ⟨γ, hγ⟩ := IsCyclic.exists_monoid_generator (α := Fqˣ)
    have ho : orderOf γ = 8380416 := by
      rw [orderOf_eq_card_of_forall_mem_powers hγ, Nat.card_eq_fintype_card, ZMod.card_units q]
      norm_num [q]
    obtain ⟨k, hk⟩ := hγ (Units.mk0 g h)
    have hk' : (γ : Fq) ^ k = g := by simpa using congrArg Units.val hk
    have hd : orderOf γ ∣ k * 2793472 := by
      rw [orderOf_dvd_iff_pow_eq_one]
      ext
      rw [Units.val_pow_eq_pow_val, pow_mul, hk', hg, Units.val_one]
    rw [ho] at hd
    obtain ⟨j, rfl⟩ : 3 ∣ k := by omega
    exact ⟨(γ : Fq) ^ j, by rw [← pow_mul, mul_comm, hk']⟩

/-- The code's test on `r = g^(q - 1 - 1862315)`: `r² (r g) = 1` exactly if `g` is a cube, `r` is the inverse of
`g^1862315`, and that is a cube root of a cube `g`. -/
theorem inverse_cube {g : Fq} (h : g ≠ 0) :
    (g ^ (q - 1 - 1862315) * g ^ (q - 1 - 1862315) * (g ^ (q - 1 - 1862315) * g) = 1 ↔ ∃ s, s ^ 3 = g) ∧
    g ^ (q - 1 - 1862315) = (g ^ 1862315)⁻¹ ∧ ((∃ s, s ^ 3 = g) → (g ^ 1862315) ^ 3 = g) := by
  have e : q - 1 - 1862315 = 6518101 := by norm_num [q]
  have e3 : (q - 1) / 3 = 2793472 := by norm_num [q]
  rw [e, cube_iff h, e3]
  refine ⟨?_, ?_, fun hg => ?_⟩
  · have : g ^ 6518101 * g ^ 6518101 * (g ^ 6518101 * g) = g ^ 8380416 * g ^ 8380416 * g ^ 2793472 := by
      simp only [← pow_add, ← pow_succ]
    rw [this, fermat h, one_mul, one_mul]
  · exact eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact fermat h)
  · have : (g ^ 1862315) ^ 3 = g ^ 2793472 * g ^ 2793472 * g := by
      simp only [← pow_add, ← pow_succ, ← pow_mul]
    rw [this, hg, one_mul, one_mul]

/-- `Circuit.root` gives the root in `[0, (q - 1)/2]`. -/
theorem root_eq {g s : Fq} (hs : s * s = g) (hl : s.val ≤ q / 2) : Gyre.Circuit.root g = s := by
  obtain ⟨ht, hg⟩ := Classical.epsilon_spec (p := fun s : Fq => s.val ≤ q / 2 ∧ s * s = g) ⟨s, hl, hs⟩
  change (Gyre.Circuit.root g).val ≤ q / 2 at ht
  change Gyre.Circuit.root g * Gyre.Circuit.root g = g at hg
  rcases mul_self_eq_mul_self_iff.1 (hg.trans hs.symm) with h | h
  · exact h
  · rw [h, ZMod.neg_val] at ht
    split_ifs at ht with h0
    · rw [h, h0, neg_zero]
    · have := ZMod.val_lt s
      simp only [q] at *
      omega

/-- Turn `i` of the loop of Tonelli and Shanks on `(c, r, t)`, which keeps `r² = g t`. -/
def shanksStep (x : Fq × Fq × Fq) (i : ℕ) : Fq × Fq × Fq :=
  if x.2.2 ^ 2 ^ (11 - i) ≠ 1 then (x.1 * x.1, x.2.1 * x.1, x.2.2 * (x.1 * x.1)) else (x.1 * x.1, x.2.1, x.2.2)

/-- The code's candidate root of `g`: twelve turns from `c = 10^1023 = 1938117`, `r = g^512` and `t = g^1023`. -/
def shanks (g : Fq) : Fq :=
  ((List.range 12).foldl shanksStep (1938117, g ^ 511 * g, g ^ 511 * (g ^ 511 * g))).2.1

/-- A turn halves the bound on the order of `t`. -/
theorem shanksStep_keeps {g : Fq} {x : Fq × Fq × Fq} {i : ℕ} (hi : i < 12) (hr : x.2.1 * x.2.1 = g * x.2.2)
    (ht : x.2.2 ^ 2 ^ (12 - i) = 1) (hc : x.1 ^ 2 ^ (12 - i) = -1) :
    (shanksStep x i).2.1 * (shanksStep x i).2.1 = g * (shanksStep x i).2.2 ∧
    (shanksStep x i).2.2 ^ 2 ^ (11 - i) = 1 ∧ (shanksStep x i).1 ^ 2 ^ (11 - i) = -1 := by
  have e : 2 ^ (12 - i) = 2 ^ (11 - i) + 2 ^ (11 - i) := by
    rw [show 12 - i = 11 - i + 1 by omega, pow_succ]; omega
  rw [e, pow_add] at ht hc
  unfold shanksStep
  split_ifs with h
  · have hm := (mul_self_eq_one_iff.1 ht).resolve_left h
    refine ⟨by linear_combination x.1 * x.1 * hr, ?_, by rw [mul_pow, hc]⟩
    rw [mul_pow, mul_pow, hc, hm]; ring
  · exact ⟨hr, not_not.1 h, by rw [mul_pow, hc]⟩

/-- On a square the candidate is a root. -/
theorem shanks_sq {g : Fq} (h : IsSquare g) : shanks g * shanks g = g := by
  rcases eq_or_ne g 0 with rfl | h0
  · have : ∀ (l : List ℕ) (x : Fq × Fq × Fq), x.2.1 = 0 → (l.foldl shanksStep x).2.1 = 0 := by
      intro l
      induction l with
      | nil => exact fun _ h => h
      | cons i l ih => exact fun x hx => ih _ (by unfold shanksStep; split_ifs <;> simp [hx])
    rw [shanks, this _ _ (by simp), mul_zero]
  have he : g ^ (q / 2) = 1 := (ZMod.euler_criterion q h0).1 h
  have key : ∀ k ≤ 12, let x := (List.range k).foldl shanksStep (1938117, g ^ 511 * g, g ^ 511 * (g ^ 511 * g))
      x.2.1 * x.2.1 = g * x.2.2 ∧ x.2.2 ^ 2 ^ (12 - k) = 1 ∧ x.1 ^ 2 ^ (12 - k) = -1 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by simp only [List.range_zero, List.foldl_nil]; ring, ?_, ?_⟩
      · simp only [List.range_zero, List.foldl_nil, ← pow_succ, ← pow_add, ← pow_mul]
        exact he
      · simp only [List.range_zero, List.foldl_nil, Nat.sub_zero]
        iterate 12 rw [pow_succ 2, pow_mul]
        decide
    | succ k ih =>
      intro hk
      obtain ⟨hr, ht, hc⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, show 12 - (k + 1) = 11 - k by omega]
      exact shanksStep_keeps (by omega) hr ht hc
  obtain ⟨hr, ht, -⟩ := key 12 le_rfl
  rw [Nat.sub_self, pow_zero, pow_one] at ht
  rw [shanks, hr, ht, mul_one]

/-- The constants of the code. -/
theorem constants : (4190209 : Fq) = 2⁻¹ ∧ (4954113 : Fq) = 1898495⁻¹ ∧ (1898495 : Fq) ^ 2 = -3 ∧
    (1938117 : Fq) = 10 ^ 1023 := by
  refine ⟨eq_inv_of_mul_eq_one_left (by decide), eq_inv_of_mul_eq_one_left (by decide), by decide, ?_⟩
  rw [show 1023 = 3 * (11 * 31) from rfl, pow_mul, pow_mul]
  decide

end Refine.Gyre
