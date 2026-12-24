import Graupel.Moves.Quantum.Witness.Size
import Graupel.Moves.Quantum.Witness.Spec
/-! # With calls in superposition: what the terms on capsules and on pair keys cost -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Control
open Real Finset Graupel.Reshare.Moves.Steady.Sizes
set_option exponentiation.threshold 600

theorem factor : Factor := fun S _ _ _ L _ σ F B _ _ _ _ q d h M n u a a0 s1 room big => by
  have each (b : Bool) : a ≤ finds F σ n b B q d h := by
    simp only [finds]
    set c : ℝ := ((h + 2 ^ 10 * ∑ r, n r : ℕ) : ℝ) with hc
    have c0 : 0 ≤ c := by positivity
    have r : (8 * (q + c) * (d + 1) : ℝ) < 2 ^ 256 := by rw [hc]; exact_mod_cast room
    have η0 : (0 : ℝ) ≤ 8 * (q + c) / 2 ^ 256 := by positivity
    have lt : 8 * (q + c) / 2 ^ 256 * (d + 1) < (1 : ℝ) := by
      rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; exact r
    have pos : (0 : ℝ) ≤ 8 * (q + c) / 2 ^ 256 * (d + 1) := by positivity
    have s0 : (0 : ℝ) ≤ slots n * (slots n - 1) / 2 ^ 256 := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    rw [le_div_iff₀ (by linarith)]
    nlinarith [big b]
  have r (b : Bool) : √(d * a) ≤ √(d * finds F σ n b B q d h) := sqrt_le_sqrt (mul_le_mul_of_nonneg_left (each b) (by positivity))
  have e : 16 * d * a = (4 * √(d * a)) ^ 2 := by rw [mul_pow, sq_sqrt (by positivity)]; ring
  rw [e]
  refine above (by unfold Adaptive.calls; positivity) ENNReal.toReal_nonneg (by positivity)
    (le_add_of_nonneg_of_le (sum_nonneg fun _ _ => by positivity) ?_)
  rw [Fintype.sum_bool]; linarith [r true, r false]
theorem void : Void := fun _ _ _ _ L _ σ F B _ _ _ _ q d h M n u a c => by
  have p : (0 : ℝ) ≤ d * q := by positivity
  have low {a m k : ℝ} (k0 : 0 ≤ k) (hk : k ≤ d * q) (m0 : 0 ≤ m) {m' : ℝ} (hm : m ≤ m') (h : a ^ 2 ≤ k * m / 2 ^ 256) :
      a ≤ √(d * q * m' / 2 ^ 256) :=
    le_sqrt_of_sq_le (h.trans (div_le_div_of_nonneg_right (mul_le_mul hk hm m0 p) (by positivity)))
  refine (one_pow 2).symm.trans_le (above (by unfold Adaptive.calls; positivity) ENNReal.toReal_nonneg zero_le_one
    (le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => mul_nonneg zero_le_two (sqrt_nonneg _))))
  simp only [Fin.sum_univ_four, meets, Matrix.cons_val]
  have a' : (2 : ℝ) ^ 217 ≤ d * q := by exact_mod_cast a
  have c' : (2 : ℝ) ^ 32 ≤ u := by exact_mod_cast c
  have r₂ := low (a := 0.176) (m := 2 ^ 34) (m' := 4 * u) (by positivity) a' (by positivity) (by linarith) (by norm_num)
  have r₃ := low (a := 0.125) (m := 2 ^ 33) (m' := 2 * u) (by positivity) a' (by positivity) (by linarith) (by norm_num)
  have r₀ := sqrt_nonneg (d * q * (128 * (L.last + 1) + 1) / 2 ^ 256 : ℝ)
  have r₁ := sqrt_nonneg (d * q * (L.last + 1) / 2 ^ 256 : ℝ)
  linarith
theorem prices : Prices := ⟨factor, void⟩
end Graupel.Reshare.Moves.Steady.Control
