import Model.Lighter.AsCast
/-! The pointwise inequality, and the final constants as real numbers. -/
set_option linter.unusedSectionVars false
namespace Lighter.As
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej Rej.Asm Classical
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub Rej.EA
set_option exponentiation.threshold 500
theorem renyi_pt {g u L B : ℝ} (e : Nat) (hg : 0 ≤ g) (hgu : g ≤ u) (L0 : 0 < L) (B0 : 0 ≤ B) (hu : u - L ≤ B * L) :
    g ^ (e + 2) / L ^ (e + 1) ≤ L + ((e : ℝ) + 2) * (u - L) + ((e : ℝ) + 2) * ((e : ℝ) + 1) / 2 * (1 + B) ^ e * ((u - L) * (u - L) * L⁻¹) := by
  have iL := Noise.inv_pos' L0
  have mL := Field.mul_inv_cancel (a := L) (by grind)
  have x0 : 0 ≤ u * L⁻¹ := mul_nonneg' (by grind) (Std.le_of_lt iL)
  have xm : u * L⁻¹ ≤ 1 + B := by
    apply Noise.le_of_mul_le L0
    have e1 : L * (u * L⁻¹) = u * (L * L⁻¹) := by grind
    rw [e1, mL]
    grind
  have t := mul_le_left (Std.le_of_lt L0) (pow_taylor x0 (show 1 ≤ 1 + B by grind) xm e)
  have p1 := pow_le_pow_left' hg hgu (e + 2)
  have pL := Noise.pow_pos' L0 (e + 1)
  have ip := Noise.inv_pos' pL
  have mp := Field.mul_inv_cancel (a := L ^ (e + 1)) (by grind)
  have pp := Noise.pow_mul_inv_pow (a := L) (by grind) (e + 1)
  have q : (L ^ (e + 1))⁻¹ = L⁻¹ ^ (e + 1) := by
    generalize (L ^ (e + 1))⁻¹ = a at *
    generalize L⁻¹ ^ (e + 1) = c at *
    generalize L ^ (e + 1) = d at *
    calc a = (d * c) * a := by rw [pp, Semiring.one_mul]
      _ = (d * a) * c := by grind
      _ = c := by rw [mp, Semiring.one_mul]
  have e2 : L * (u * L⁻¹) ^ (e + 2) = u ^ (e + 2) * L⁻¹ ^ (e + 1) := by
    rw [CommSemiring.mul_pow, Semiring.pow_succ L⁻¹ (e + 1)]
    have : L * (u ^ (e + 2) * (L⁻¹ ^ (e + 1) * L⁻¹)) = u ^ (e + 2) * L⁻¹ ^ (e + 1) * (L * L⁻¹) := by grind
    rw [this, mL, Semiring.mul_one]
  have p2 := mul_le_right (Std.le_of_lt ip) p1
  rw [Field.div_eq_mul_inv]
  rw [q] at p2 ⊢
  rw [e2] at t
  generalize ((e : ℝ) + 2) * ((e : ℝ) + 1) / 2 * (1 + B) ^ e = C at *
  generalize g ^ (e + 2) * L⁻¹ ^ (e + 1) = z1 at *
  generalize u ^ (e + 2) * L⁻¹ ^ (e + 1) = z2 at *
  generalize (e : ℝ) + 2 = a at *
  generalize L⁻¹ = j at *
  have e3 : L * (1 + a * (u * j - 1) + C * ((u * j - 1) * (u * j - 1)))
      = L + a * (u * (L * j) - L) + C * (u * u * j * (L * j) - 2 * u * (L * j) + L) := by grind
  have e4 : C * ((u - L) * (u - L) * j) = C * (u * u * j - 2 * u * (L * j) + L * (L * j)) := by grind
  rw [e3, mL] at t
  rw [e4, mL]
  grind

/-- The integrand of the power sum, with indicators i, g1, g0 of the box and of the two good sets. -/
theorem renyi_cases {g u L B0 B1 D0 D1 i g1 g0 : ℝ} (e : Nat) (hg : 0 ≤ g) (hgu : g ≤ u) (b0 : 0 ≤ B0) (b1 : 0 ≤ B1) (d0 : 0 < D0) (d1 : 0 ≤ D1)
    (L0 : 0 < L) (hi : i = 0 ∨ i = 1) (h1 : g1 = 0 ∨ (g1 = 1 ∧ L ≤ D1 ∧ ab (u - L) ≤ B1 * L)) (h0 : g0 = 0 ∨ (g0 = 1 ∧ D0 ≤ L ∧ ab (u - L) ≤ B0 * L)) :
    (i * g1 * g) ^ (e + 2) / L ^ (e + 1) ≤ ((e : ℝ) + 2) * u + (-((e : ℝ) + 1) * (i * g1 * L) + ((e : ℝ) + 2) * ((e : ℝ) + 1) / 2 *
      ((1 + B0) ^ e * D0⁻¹ * (i * g0 * ((u - L) * (u - L))) + (1 + B1) ^ e * (B1 * B1) * D1 * (i * (1 - g0)))) := by
  have n0 := Noise.cast_nonneg (K := ℝ) e
  have c0 : 0 ≤ ((e : ℝ) + 2) * ((e : ℝ) + 1) / 2 := by
    have a := mul_nonneg' (a := (e : ℝ) + 2) (b := (e : ℝ) + 1) (by grind) (by grind); grind
  have p0 := pow_nonneg' (show 0 ≤ 1 + B0 by grind) e
  have p1 := pow_nonneg' (show 0 ≤ 1 + B1 by grind) e
  have i0 := Noise.inv_pos' d0
  have k0 := mul_nonneg' (mul_nonneg' p0 (Std.le_of_lt i0)) (sq_nn (u - L))
  have k1 := mul_nonneg' (mul_nonneg' p1 (sq_nn B1)) d1
  have u0 := mul_nonneg' (a := (e : ℝ) + 2) (b := u) (by grind) (by grind)
  have iL := Noise.inv_pos' L0
  have mL := Field.mul_inv_cancel (a := L) (by grind)
  have z : ∀ x : ℝ, (0 * x) ^ (e + 2) / L ^ (e + 1) = 0 := fun x => by
    rw [Semiring.zero_mul, Semiring.pow_succ, Semiring.mul_zero, Field.div_eq_mul_inv, Semiring.zero_mul]
  have r0 := fun h => renyi_pt (B := B0) e hg hgu L0 b0 h
  have r1 := fun h => renyi_pt (B := B1) e hg hgu L0 b1 h
  have a := le_ab (u - L)
  rcases hi with rfl | rfl
  · rw [Semiring.zero_mul g1, z]; grind
  rcases h1 with rfl | ⟨rfl, l1, m1⟩
  · rw [Semiring.mul_zero, z]
    rcases h0 with rfl | ⟨rfl, _⟩
    · have := mul_nonneg' c0 k1; grind
    · have := mul_nonneg' c0 k0; grind
  simp only [Semiring.one_mul]
  rcases h0 with rfl | ⟨rfl, l0, m0⟩
  · have s1 := Noise.mul_le_mul4 (ab_nonneg _) m1 (ab_nonneg _) m1
    rw [ab_sq] at s1
    have s2 := mul_le_right (Std.le_of_lt iL) s1
    have s3 : B1 * L * (B1 * L) * L⁻¹ = B1 * B1 * L * (L * L⁻¹) := by grind
    rw [s3, mL, Semiring.mul_one] at s2
    have s4 := mul_le_left (mul_nonneg' c0 p1) (Std.le_trans s2 (mul_le_left (sq_nn B1) l1))
    have := r1 (by grind)
    generalize g ^ (e + 2) / L ^ (e + 1) = w at *
    generalize (u - L) * (u - L) * L⁻¹ = w' at *
    grind
  · have s1 := mul_le_left (mul_nonneg' (mul_nonneg' c0 p0) (sq_nn (u - L))) (Sm.inv_anti d0 l0)
    have := r0 (by grind)
    generalize g ^ (e + 2) / L ^ (e + 1) = w at *
    generalize L⁻¹ = j at *
    generalize D0⁻¹ = j' at *
    grind

theorem del_eq (C : Num) : ofRat C.del = 11 / 10 * ofRat (C.be true) + 32 * ofRat C.dW + ofRat Num.e1 := by
  unfold Num.del
  simp only [Real.ofRat_add, Real.ofRat_mul, Real.ofRat_div]; rfl

theorem rho_eq (C : Num) (e : Nat) : ofRat (C.rho e) = 1 + ((e : ℝ) + 2) * (ofRat C.epsW + 11 / 10 * ofRat (C.be true) + ofRat Num.e1)
    + ((e : ℝ) + 2) * ((e : ℝ) + 1) / 2 * ((1 + ofRat (C.B false)) ^ e * (ofRat C.cA - 32 * ofRat C.cB * ofRat C.plo)
      / (1 - ofRat (C.th false) - ofRat Num.e1) + (1 + ofRat (C.B true)) ^ e * ofRat (C.B true) ^ 2 * (1 + ofRat (C.th true) + ofRat Num.e1)
        * (ofRat (C.be false) + ofRat Num.e1)) := by
  unfold Num.rho
  simp only [Real.ofRat_add, Real.ofRat_mul, Real.ofRat_div, Real.ofRat_sub, Real.ofRat_pow]; rfl
end Lighter.As
