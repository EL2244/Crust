import MoulinTables.Proof.Two.Scatter
import MoulinTables.Proof.Verdict.Threshold

/-! # The digit `d'(v)` follows `v/M₀` on the circle -/
noncomputable section
namespace MoulinTables.Two
open Common Finset
open MoulinCores.Threshold (exists_lift)
variable {m : ℕ}

theorem modulus_ge (m : ℕ) : (95041567 : ℝ) ≤ modulus m := by
  have : 95041567 ≤ modulus m := by unfold modulus primes; split <;> decide
  exact_mod_cast this
/-- The inverses of the cofactors. -/
theorem cofactors (m : ℕ) : ∃ (ι : Fin 5 → ℕ) (c : ℕ), (∀ i, 0 < primes m i ∧ modulus m / primes m i * ι i % primes m i = 1 % primes m i ∧
    primes m i * (modulus m / primes m i) = modulus m) ∧ ∑ i, modulus m / primes m i * ι i = 1 + modulus m * c := by
  unfold modulus primes; split
  exacts [⟨![18, 25, 17, 5, 10], 2, by decide⟩, ⟨![32, 13, 17, 51, 35], 3, by decide⟩]
theorem times_inverse {p n ι : ℕ} [NeZero p] (h : n * ι % p = 1 % p) (v : ℕ) :
    ∃ k : ℤ, (((v : ZMod p) * (n : ZMod p)⁻¹).val : ℤ) = v * ι + p * k := by
  have : (n : ZMod p) * ι = 1 := by rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']; exact h
  rw [ZMod.inv_eq_of_mul_eq_one _ _ _ this]
  exact exists_lift (by push_cast; rw [ZMod.natCast_zmod_val])

theorem digit_near {p' : ℕ} (hp : 0 < p') (v : Fm m) : ∃ k : ℤ, |(digit p' v : ℝ) / p' - v.val / modulus m - k| ≤ 5 / 2 / p' := by
  obtain ⟨ι, c, h, hs⟩ := cofactors m
  have M0 : (0 : ℝ) < modulus m := lt_of_lt_of_le (by norm_num) (modulus_ge m)
  have p0 : (0 : ℝ) < p' := by exact_mod_cast hp
  set y := fun i => (v.val : ZMod (primes m i)) * ((modulus m / primes m i : ℕ) : ZMod (primes m i))⁻¹ with hy
  have one (i) : ∃ k : ℤ, ∃ e : ℝ, |e| ≤ 1 / 2 ∧
      (near p' (y i) : ℝ) = p' * (v.val * (modulus m / primes m i * ι i : ℕ) / modulus m + k) + e := by
    haveI : NeZero (primes m i) := ⟨(h i).1.ne'⟩
    obtain ⟨k, hk⟩ := times_inverse (h i).2.1 v.val
    refine ⟨k, off p' (y i), Scatter.abs_off _ _, ?_⟩
    have q0 : (0 : ℝ) < primes m i := by exact_mod_cast (h i).1
    have e1 : ((y i).val : ℝ) = v.val * ι i + primes m i * k := by exact_mod_cast hk
    have e2 : (primes m i : ℝ) * (modulus m / primes m i : ℕ) = modulus m := by exact_mod_cast (h i).2.2
    rw [off, e1, Nat.cast_mul]
    generalize ((modulus m / primes m i : ℕ) : ℝ) = n at e2 ⊢
    rw [← e2] at M0 ⊢
    have n0 : n ≠ 0 := by rintro rfl; simp at M0
    field_simp
    ring
  choose k e he hk using one
  have hN : ((∑ i, near p' (y i) : ℕ) : ℝ) = p' * (v.val / modulus m + (v.val * c + ∑ i, k i : ℤ)) + ∑ i, e i := by
    have hs' : ∑ i, ((modulus m / primes m i * ι i : ℕ) : ℝ) = 1 + modulus m * c := by exact_mod_cast hs
    rw [Nat.cast_sum, sum_congr rfl fun i _ => hk i, sum_add_distrib, ← mul_sum, sum_add_distrib, ← sum_div, ← mul_sum, hs']
    push_cast
    field_simp
    ring
  have hE : |∑ i, e i| ≤ 5 / 2 := (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => he i).trans (by norm_num))
  have hd : (digit p' v : ℝ) = (∑ i, near p' (y i) : ℕ) - p' * ((∑ i, near p' (y i)) / p' : ℕ) := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast Nat.mod_add_div (∑ i, near p' (y i)) p'
  refine ⟨v.val * c + ∑ i, k i - ((∑ i, near p' (y i)) / p' : ℕ), ?_⟩
  rw [hd, hN, Int.cast_sub, Int.cast_natCast]
  generalize (((∑ i, near p' (y i)) / p' : ℕ) : ℝ) = a
  generalize ((v.val * c + ∑ i, k i : ℤ) : ℝ) = b
  rw [show (p' * (v.val / modulus m + b) + ∑ i, e i - p' * a) / p' - v.val / modulus m - (b - a) = (∑ i, e i) / p' by field_simp; ring,
    abs_div, abs_of_pos p0]
  gcongr

/-- The gap between the index and `v/M₀ + Λ'/L` is under one cell and five digits. -/
theorem gap_le (r : Row) {p' : ℕ} (hp : 61 ≤ p') (v : Fm m) :
    Int.fract ((arc r p' v : ℝ) / r.cells - v.val / modulus m - lead r m) ≤ 1 / r.cells + 5 / p' := by
  obtain ⟨k, hk⟩ := digit_near (p' := p') (by omega) v
  have G0 := r.cells_pos
  have G1 : (16 : ℝ) ≤ r.cells := by cases r <;> norm_num [Row.cells]
  have p0 : (61 : ℝ) ≤ p' := by exact_mod_cast hp
  have g0 := Int.le_ceil (r.cells * (((digit p' v : ℝ) + 5 / 2) / p' + lead r m))
  have g1 := Int.ceil_lt_add_one (r.cells * (((digit p' v : ℝ) + 5 / 2) / p' + lead r m))
  rw [← arc] at g0 g1
  have a0 : ((digit p' v : ℝ) + 5 / 2) / p' + lead r m ≤ arc r p' v / r.cells := by rw [le_div_iff₀ G0]; linarith
  have a1 : (arc r p' v : ℝ) / r.cells ≤ ((digit p' v : ℝ) + 5 / 2) / p' + lead r m + 1 / r.cells := by
    rw [div_le_iff₀ G0, add_mul _ (1 / _), one_div_mul_cancel G0.ne']; linarith
  have c1 : (1 : ℝ) / r.cells ≤ 1 / 16 := by gcongr
  have c2 : (5 : ℝ) / p' ≤ 5 / 61 := by gcongr
  have c3 : (5 : ℝ) / 2 / p' = 5 / p' / 2 := by ring
  rw [add_div] at a0 a1
  rw [abs_le] at hk
  rw [← Int.fract_sub_intCast _ k, Int.fract_eq_self.2 ⟨by linarith [hk.1], by linarith [hk.2]⟩]
  linarith [hk.2]

end MoulinTables.Two
