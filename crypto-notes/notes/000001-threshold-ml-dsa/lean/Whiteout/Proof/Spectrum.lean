import Whiteout.Proof.Base.Spectrum
import Whiteout.Proof.Vectors
/-! # The integer spectrum bounds the true one -/

noncomputable section
namespace Whiteout
open Real

theorem om_pow (m : ℕ) :
    Base.Ring.om ^ m = ((Real.cos (π * m / 256) : ℝ) : ℂ) + ((Real.sin (π * m / 256) : ℝ) : ℂ) * Complex.I := by
  unfold Base.Ring.om
  rw [← Complex.exp_nat_mul]
  have e : (m : ℂ) * (2 * (π : ℂ) * Complex.I / ((512 : ℕ) : ℂ)) = ((π * m / 256 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem cos_mod (m : ℕ) : Real.cos (π * ((m % 512 : ℕ) : ℝ) / 256) = Real.cos (π * m / 256) := by
  have h := Nat.div_add_mod m 512
  have e : π * (m : ℝ) / 256 = π * ((m % 512 : ℕ) : ℝ) / 256 + ((m / 512 : ℕ) : ℝ) * (2 * π) := by
    have : (m : ℝ) = 512 * ((m / 512 : ℕ) : ℝ) + ((m % 512 : ℕ) : ℝ) := by exact_mod_cast h.symm
    rw [this]; ring
  rw [e, Real.cos_add_nat_mul_two_pi]

theorem sin_eq (m : ℕ) : Real.sin (π * m / 256) = Real.cos (π * (((m + 384) % 512 : ℕ) : ℝ) / 256) := by
  rw [cos_mod, ← Real.cos_sub_pi_div_two]
  have e : π * ((m + 384 : ℕ) : ℝ) / 256 = (π * m / 256 - π / 2) + ((1 : ℕ) : ℝ) * (2 * π) := by
    push_cast; ring
  rw [e, Real.cos_add_nat_mul_two_pi]

theorem sum_abs (c : Base.Ring.Chal) : ∑ k : Fin 256, |(c.1 k : ℝ)| = 49 := by
  obtain ⟨h1, h2⟩ := c.2
  have e : ∀ k, |(c.1 k : ℝ)| = if c.1 k ≠ 0 then 1 else 0 := by
    intro k
    rcases h1 k with h | h | h <;> simp [h]
  simp only [e]
  rw [Finset.sum_boole]
  have : (Finset.univ.filter fun k => c.1 k ≠ 0).card = 49 := h2
  rw [this]; norm_num

theorem table_close (c : Base.Ring.Chal) (g : Fin 256 → ℕ) :
    |2 ^ 24 * ∑ k : Fin 256, (c.1 k : ℝ) * Real.cos (π * (g k : ℝ) / 256) -
      ((∑ k : Fin 256, c.1 k * cosine (g k) : ℤ) : ℝ)| ≤ 49 / 2 := by
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ k : Fin 256, |2 ^ 24 * ((c.1 k : ℝ) * Real.cos (π * (g k : ℝ) / 256)) - (c.1 k : ℝ) * cosine (g k)|
      ≤ |(c.1 k : ℝ)| * (1 / 2) := by
    intro k
    rw [show 2 ^ 24 * ((c.1 k : ℝ) * Real.cos (π * (g k : ℝ) / 256)) - (c.1 k : ℝ) * cosine (g k) =
      (c.1 k : ℝ) * (2 ^ 24 * Real.cos (π * (g k : ℝ) / 256) - (cosine (g k) : ℝ)) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sub_round _) (abs_nonneg _)
  refine (Finset.sum_le_sum fun k _ => this k).trans ?_
  rw [← Finset.sum_mul, sum_abs]; norm_num

theorem sq_le_of_abs {x : ℝ} {r : ℤ} (h : |(2 : ℝ) ^ 24 * x - r| ≤ 49 / 2) :
    ((2 : ℝ) ^ 24 * x) ^ 2 ≤ ((r.natAbs + 49 : ℕ) : ℝ) ^ 2 := by
  have hr : ((r.natAbs : ℕ) : ℝ) = |(r : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have h1 : |2 ^ 24 * x| ≤ |(r : ℝ)| + 49 := by
    have := abs_add_le (2 ^ 24 * x - (r : ℝ)) (r : ℝ)
    rw [sub_add_cancel] at this
    calc |2 ^ 24 * x| ≤ |2 ^ 24 * x - (r : ℝ)| + |(r : ℝ)| := this
      _ ≤ 49 / 2 + |(r : ℝ)| := by gcongr
      _ ≤ |(r : ℝ)| + 49 := by rw [add_comm]; gcongr; norm_num
  push_cast
  rw [hr]
  calc (2 ^ 24 * x) ^ 2 = |2 ^ 24 * x| ^ 2 := (sq_abs _).symm
    _ ≤ (|(r : ℝ)| + 49) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2

theorem le_shift {y : ℝ} {X : ℕ} (h : (2 : ℝ) ^ 48 * y ≤ X) : (2 : ℝ) ^ 8 * y ≤ ((X >>> 40 + 1 : ℕ) : ℝ) := by
  have hlt : X < (X >>> 40 + 1) * 2 ^ 40 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.add_mul, one_mul]
    exact Nat.lt_div_mul_add (by positivity)
  have hlt' : (X : ℝ) < ((X >>> 40 + 1 : ℕ) : ℝ) * 2 ^ 40 := by exact_mod_cast hlt
  have : (2 : ℝ) ^ 8 * y * 2 ^ 40 = 2 ^ 48 * y := by ring
  exact le_of_mul_le_mul_right (this ▸ h.trans hlt'.le) (by positivity)

theorem spectrum_ge (c : Base.Ring.Chal) (j : Fin 128) : (2 : ℝ) ^ 8 * Base.Ring.specAt c.1 (Base.Ring.zz j) ≤ spectrum c.1 j := by
  have hz : ∀ k : ℕ, Base.Ring.zz j ^ k = Base.Ring.om ^ (k * (2 * j + 1)) := by
    intro k; unfold Base.Ring.zz; rw [← pow_mul, mul_comm]
  have hre : (∑ k : Fin 256, (c.1 k : ℂ) * Base.Ring.zz j ^ (k : ℕ)).re =
      ∑ k : Fin 256, (c.1 k : ℝ) * Real.cos (π * (((k : ℕ) * (2 * j + 1) % 512 : ℕ) : ℝ) / 256) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hz, om_pow, cos_mod]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_im]
    push_cast
    ring
  have him : (∑ k : Fin 256, (c.1 k : ℂ) * Base.Ring.zz j ^ (k : ℕ)).im =
      ∑ k : Fin 256, (c.1 k : ℝ) * Real.cos (π * (((k : ℕ) * (2 * j + 1) + 384) % 512 : ℕ) / 256) := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hz, om_pow, sin_eq]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_im]
    push_cast
    ring
  have a := sq_le_of_abs (table_close c fun k => (k : ℕ) * (2 * j + 1) % 512)
  have b := sq_le_of_abs (table_close c fun k => ((k : ℕ) * (2 * j + 1) + 384) % 512)
  rw [← hre] at a
  rw [← him] at b
  refine le_shift ?_
  rw [Base.Ring.specAt, Complex.sq_norm, Complex.normSq_apply, Nat.cast_add, Nat.cast_pow, Nat.cast_pow]
  nlinarith

/-- A vector whose integer spectrum is at least `2^24` at every root. -/
theorem spectrum_big (j : Fin 128) : 2 ^ 8 * 65536 ≤ spectrum (Pi.single 0 256) j := by
  have h : (2 : ℝ) ^ 8 * 65536 ≤ spectrum (Pi.single 0 256) j := by
    refine le_shift ?_
    have e : ∑ i : Fin 256, (Pi.single 0 256 : Fin 256 → ℤ) i * cosine (i * (2 * j + 1) % 512) = 256 * 2 ^ 24 := by
      rw [Finset.sum_eq_single 0 (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul]) (by simp)]
      have : ((2 : ℝ) ^ 24) = ((2 ^ 24 : ℤ) : ℝ) := by norm_num
      simp only [Pi.single_eq_same, cosine, Fin.val_zero, zero_mul, Nat.zero_mod, Nat.cast_zero, mul_zero, zero_div,
        Real.cos_zero, mul_one]
      rw [this, round_intCast]
    rw [e]
    exact_mod_cast le_add_right (by norm_num)
  exact_mod_cast h

end Whiteout
end
