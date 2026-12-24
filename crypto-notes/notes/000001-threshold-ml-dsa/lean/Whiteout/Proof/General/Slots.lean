import Whiteout.Proof.Base.Spectrum
import Whiteout.Proof.Base.Widths
import Whiteout.Proof.General.Simulated
/-! # The ledger of slots -/

section
open MeasureTheory
open scoped BigOperators Matrix
namespace Whiteout.General.Slots
noncomputable def rt (g : ℕ) : ℝ := √((max g 1 : ℕ) : ℝ)
theorem rt_pos (g : ℕ) : 0 < rt g := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < max g 1))
theorem rt_eq {g : ℕ} (h : 1 ≤ g) : rt g = √(g : ℝ) := by rw [rt, max_eq_left h]

theorem slot_eq {ζ : ℂ} (h : Base.Ring.Slot ζ) : ∃ j : Fin 128, ζ = Base.Ring.zz j := by
  have h5 : ζ ^ 512 = 1 := by rw [show 512 = 256 * 2 from rfl, pow_mul, h.1]; norm_num
  obtain ⟨i, hi, e⟩ := Base.Ring.om_prim.eq_pow_of_pow_eq_one h5
  have hodd : Odd i := by
    rcases Nat.even_or_odd i with ⟨a, ha⟩ | ho
    · exfalso
      have : ζ ^ 256 = 1 := by
        rw [← e, ← pow_mul, ha, show (a + a) * 256 = 512 * a by ring, pow_mul, Base.Ring.om_prim.pow_eq_one, one_pow]
      rw [h.1] at this; norm_num at this
    · exact ho
  obtain ⟨j, rfl⟩ := hodd
  have him : ζ.im = Real.sin (2 * Real.pi * ((2 * j + 1 : ℕ) : ℝ) / 512) := by
    rw [← e, Base.Ring.om, ← Complex.exp_nat_mul,
      show ((2 * j + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (512 : ℕ)) =
        ((2 * Real.pi * ((2 * j + 1 : ℕ) : ℝ) / 512 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
  have hj : j < 128 := by
    by_contra hn
    have h1 : (257 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 257 ≤ 2 * j + 1)
    have h2 : ((2 * j + 1 : ℕ) : ℝ) ≤ 512 := by exact_mod_cast hi.le
    have hp := Real.pi_pos
    have : Real.sin (2 * Real.pi * ((2 * j + 1 : ℕ) : ℝ) / 512 - 2 * Real.pi) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith)
    rw [Real.sin_sub_two_pi, ← him] at this
    exact absurd h.2 (not_lt.2 this)
  exact ⟨⟨j, hj⟩, e.symm⟩

theorem mulZ_zero : Base.Ring.mulZ (0 : Fin 256 → ℤ) = 0 := by
  ext (p | p) (p' | p') <;> simp [Base.Ring.mulZ, Base.Ring.bd, Base.Negacyclic.nega]

end Whiteout.General.Slots
end

section
open scoped BigOperators ENNReal
namespace Whiteout.General.Slots

theorem spec_le (c : Base.Ring.Chal) (j : ℕ) : Base.Ring.specAt c.1 (Base.Ring.zz j) ≤ 65536 := by
  have hz : ‖Base.Ring.zz j‖ = 1 := by unfold Base.Ring.zz; rw [norm_pow, Base.Ring.om_norm, one_pow]
  have h : ‖∑ k : Fin 256, (c.1 k : ℂ) * Base.Ring.zz j ^ (k : ℕ)‖ ≤ 256 := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _k : Fin 256, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
          rw [norm_mul, norm_pow, hz, one_pow, mul_one]
          have := c.2.1 k
          rcases this with h | h | h <;> simp [h]
      _ = 256 := by simp
  unfold Base.Ring.specAt
  nlinarith [norm_nonneg (∑ k : Fin 256, (c.1 k : ℂ) * Base.Ring.zz j ^ (k : ℕ))]

end Whiteout.General.Slots
end
