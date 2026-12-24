import Graupel.Proof.LastMessage.NumGains
/-! # Flat Graupel: the sizes of the terms in the bound -/
noncomputable section
namespace Graupel.Flat.Numbers
open Real
open Graupel.Proof
open Graupel.Proof.Two
open Graupel.Proof.Sign (phi)
open Graupel.LastMessage (unseen)

/-- From 2 ^ (-256) on, a power just below 1 is at most a small multiple. -/
theorem power_linear {x θ c : ℝ} (h : 2 ^ (-256 : ℝ) ≤ x) (θ1 : θ ≤ 1) (l : 2 ^ (256 * (1 - θ)) ≤ c) : x ^ θ ≤ c * x := by
  have p : (0 : ℝ) < 2 ^ (-256 : ℝ) := by positivity
  have x0 := p.trans_le h
  have a := rpow_le_rpow_of_nonpos p h (sub_nonpos.2 θ1)
  rw [← rpow_mul zero_le_two, show -256 * (θ - 1) = 256 * (1 - θ) by ring] at a
  calc x ^ θ = x ^ (θ - 1) * x := by rw [rpow_sub_one x0.ne', div_mul_cancel₀ _ x0.ne']
    _ ≤ c * x := mul_le_mul_of_nonneg_right (a.trans l) x0.le
theorem two_power {x y : ℝ} (j n : ℕ) (l : x ≤ j / n) (n0 : n ≠ 0) (y0 : 0 ≤ y) (h : 2 ^ j ≤ y ^ n) : (2 : ℝ) ^ x ≤ y := by
  have := Flood.two_le (x := j / n) 0 j n y (by simp) n0 y0 h
  exact (rpow_le_rpow_of_exponent_le one_le_two l).trans (by simpa using this)
theorem unseen_le : unseen ≤ 2 ^ (1.21 : ℝ) := LastMessage.unseen_le.2.trans (le_trans (by norm_num)
  (Flood.le_two 1 21 100 1.15665 (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
set_option exponentiation.threshold 600 in
/-- The hops inside the second power. y is the term on forgery, and m is the count of calls with 2 ^ 67 more. The terms on
oracle calls leave both powers. -/
theorem inside {hidden blinded early plain y m : ℝ} (c0 : 0 ≤ y) (m0 : 2 ^ 67 ≤ m) (b0 : 0 ≤ blinded) (p0 : 0 ≤ plain)
    (h₁ : hidden ≤ (1.04 * blinded) ^ (4095 / 4096 : ℝ)) (h₂ : blinded ≤ phi ^ caps.tries * early + 1 / 2 ^ 200)
    (h₃ : early ≤ 2 ^ (0.115 : ℝ) * (2 ^ (0.0001 : ℝ) / keyTestRate * plain) ^ (449 / 450 : ℝ) + 2 ^ (-136.7 : ℝ))
    (h₄ : plain ≤ y + (unseen * (m / 2 ^ 325) + (m / 2 ^ 512 + 1 / 2 ^ 197))) :
    ∃ Z, 0 ≤ Z ∧ Z + 1 / 2 ^ 151 ≤ rejection y ∧ hidden ≤ (1.04 * Z) ^ (4095 / 4096 : ℝ) + m / 2 ^ 322 := by
  have r := LastMessage.rejection_le c0 (δ := 1 / 2 ^ 197) (by positivity) le_rfl
  simp only [Actual.proved, zero_add, show (1 - 1 / 450 : ℝ) = 449 / 450 by norm_num] at r
  rw [div_eq_mul_inv (2 ^ (0.0001 : ℝ) : ℝ)] at h₃
  have k0 : 0 ≤ keyTestRate⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have k1 : keyTestRate⁻¹ ≤ 4 / 3 := (inv_anti₀ (by norm_num) Sign.Stock.rate).trans (by norm_num)
  have k2 : (2 : ℝ) ^ (0.0001 : ℝ) ≤ 1.1 := two_power 1 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have K : 2 ^ (0.0001 : ℝ) * keyTestRate⁻¹ ≤ 1.5 := (mul_le_mul k2 k1 k0 (by norm_num)).trans (by norm_num)
  have K0 : 0 ≤ 2 ^ (0.0001 : ℝ) * keyTestRate⁻¹ := by positivity
  have Φ : phi ^ caps.tries * 2 ^ (0.115 : ℝ) ≤ 1.1 := (mul_le_mul_of_nonneg_right phi_le (by positivity)).trans (by
    rw [← rpow_add two_pos]; exact two_power 1 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have Φ0 : 0 ≤ phi ^ caps.tries := pow_nonneg Sign.phi_nonneg _
  generalize phi ^ caps.tries = φ at r h₂ Φ Φ0
  have least : (2 : ℝ) ^ (-256 : ℝ) ≤ m / 2 ^ 323 := (Flood.two_small (k := 256) 256 (by norm_num)).trans (by linarith)
  have m1 : 0 ≤ m := le_trans (by positivity) m0
  have split : plain ≤ y + 1 / 2 ^ 197 + 0.6 * (m / 2 ^ 323) := by
    have b := mul_le_mul_of_nonneg_right LastMessage.unseen_le.2 (show 0 ≤ m / 2 ^ 325 by positivity)
    linarith
  have x0 : 0 ≤ m / 2 ^ 323 := by positivity
  have e : m / 2 ^ 322 = 2 * (m / 2 ^ 323) := by ring
  rw [e]
  generalize m / 2 ^ 323 = x at least split x0
  generalize 2 ^ (0.0001 : ℝ) * keyTestRate⁻¹ = κ at h₃ r K K0
  have c1 : 0 ≤ y + 1 / 2 ^ 197 := by positivity
  generalize y + 1 / 2 ^ 197 = c at r split c1
  have a : (κ * plain) ^ (449 / 450 : ℝ) ≤ (κ * c) ^ (449 / 450 : ℝ) + 1.5 * x := by
    have : κ * plain ≤ κ * c + x := by nlinarith [mul_le_mul_of_nonneg_left split K0, mul_le_mul_of_nonneg_right K x0]
    refine (rpow_le_rpow (by positivity) this (by norm_num)).trans
      ((rpow_add_le_add_rpow (by positivity) x0 (by norm_num) (by norm_num)).trans (add_le_add_right ?_ _))
    exact power_linear least (by norm_num) (two_power 7 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have A0 : 0 ≤ (κ * c) ^ (449 / 450 : ℝ) := by positivity
  generalize (κ * c) ^ (449 / 450 : ℝ) = A at a r A0
  have b : blinded ≤ φ * (2 ^ (0.115 : ℝ) * A + 2 ^ (-136.7 : ℝ)) + 1 / 2 ^ 200 + 1.65 * x := by
    have s := mul_le_mul_of_nonneg_left (h₃.trans (add_le_add_left (mul_le_mul_of_nonneg_left a (by positivity)) _)) Φ0
    have t := mul_le_mul_of_nonneg_right Φ x0
    nlinarith
  refine ⟨φ * (2 ^ (0.115 : ℝ) * A + 2 ^ (-136.7 : ℝ)) + 1 / 2 ^ 200, by positivity, by linarith, ?_⟩
  have Z0 : 0 ≤ φ * (2 ^ (0.115 : ℝ) * A + 2 ^ (-136.7 : ℝ)) + 1 / 2 ^ 200 := by positivity
  generalize φ * (2 ^ (0.115 : ℝ) * A + 2 ^ (-136.7 : ℝ)) + 1 / 2 ^ 200 = Z at b Z0
  have d : (1.716 * x) ^ (4095 / 4096 : ℝ) ≤ 1.1 * (1.716 * x) := power_linear (least.trans (by linarith)) (by norm_num)
    (two_power 1 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  refine h₁.trans ((rpow_le_rpow (by positivity) (show _ ≤ 1.04 * Z + 1.716 * x by linarith) (by norm_num)).trans
    ((rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num) (by norm_num)).trans (by linarith)))
set_option exponentiation.threshold 600 in
/-- The terms δ₀ outside the first power and δ₁ inside it join those of the bound, and their constant part moves inside
the second power. -/
theorem outside {p a b n Z r s δ₀ δ₁ : ℝ} (one : p ≤ 1) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (n0 : 0 ≤ n) (Z0 : 0 ≤ Z) (s0 : 0 ≤ s)
    (δ0 : 0 ≤ δ₀) (δ1 : 0 ≤ δ₁) (room : Z + 1 / 2 ^ 151 ≤ r) (sum : δ₀ + δ₁ ≤ n ^ 2 / 2 ^ 511 + n / 2 ^ 317 + 1 / 2 ^ 151)
    (top : p ≤ a + δ₀ + (1.0045 * s) ^ (4095 / 4096 : ℝ))
    (low : s ≤ splitFactor * (b + δ₁ + (1.04 * Z) ^ (4095 / 4096 : ℝ))) :
    p ≤ a + (1.005 * (b + n ^ 2 / 2 ^ 511 + n / 2 ^ 317 + (1.04 * r) ^ (4095 / 4096 : ℝ))) ^ (4095 / 4096 : ℝ) := by
  have inner := (fold (p := min 1 (1 / 2 ^ 151 + (1.04 * Z) ^ (4095 / 4096 : ℝ))) (a := 0) (δ := 1 / 2 ^ 151) (c := 1.04)
    (θ := 4095 / 4096) (min_le_left ..) le_rfl (by positivity) Z0 (by norm_num) (by norm_num) (by norm_num)
    ((min_le_right ..).trans_eq (by rw [zero_add]))).trans (add_le_add_right
      (rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left room (by norm_num)) (by norm_num)) _)
  rw [zero_add] at inner
  have u0 : 0 ≤ (1.04 * Z) ^ (4095 / 4096 : ℝ) := by positivity
  generalize (1.04 * Z) ^ (4095 / 4096 : ℝ) = u at inner low u0
  generalize (1.04 * r) ^ (4095 / 4096 : ℝ) = v at inner
  have q : 0 ≤ n ^ 2 / 2 ^ 511 ∧ 0 ≤ n / 2 ^ 317 := ⟨by positivity, by positivity⟩
  rcases min_le_iff.1 inner with w | w
  · exact one.trans ((one_le_rpow (by linarith [q.1, q.2]) (by norm_num)).trans (le_add_of_nonneg_left a0))
  have W : 0 ≤ b + δ₁ + u := by positivity
  have c : 1.0045 * s ≤ 1.005 * (b + δ₁ + u) := by
    have : splitFactor ≤ 1.0001 := by unfold splitFactor; norm_num
    nlinarith [mul_le_mul_of_nonneg_right this W]
  refine (fold one a0 δ0 W (by norm_num) (by norm_num) (by norm_num) (top.trans (add_le_add_right
    (rpow_le_rpow (by positivity) c (by norm_num)) _))).trans (add_le_add_right (rpow_le_rpow (by positivity) ?_ (by norm_num)) _)
  linarith
end Graupel.Flat.Numbers
