import Ogive.Proof.Plan.Grid
import RimeCapped.Proof.Basics
import Common.Tools.Renyi
/-! # The condition of no failure -/
noncomputable section
namespace Ogive.Ints
open Classical Finset Common
open RimeCapped (sure tsum_option mul_sure isSome_false none_eq_sub)
open scoped ENNReal
namespace Sure

theorem term_eq (n : ℕ) {t Q : ℝ} (t0 : 0 ≤ t) (Q0 : 0 < Q) :
    ENNReal.ofReal (t * Q) ^ (n : ℝ) * ENNReal.ofReal Q ^ (1 - (n : ℝ)) = .ofReal (t ^ n * Q) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (Nat.cast_nonneg n), ENNReal.ofReal_rpow_of_pos Q0,
    ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow t0 Q0.le, Real.rpow_natCast t, mul_assoc, ← Real.rpow_add Q0]
  simp
/-- A term lies above its tangent by a square. -/
theorem square_le {Q d : ℝ} (Q0 : 0 ≤ Q) (Q1 : Q ≤ 1) (d0 : 0 < d) : ENNReal.ofReal (Q + 16384 * d + (8192 * d) ^ 2) ≤
    ENNReal.ofReal (Q + d) ^ ((16384 : ℕ) : ℝ) * ENNReal.ofReal Q ^ (1 - ((16384 : ℕ) : ℝ)) := by
  rcases Q0.eq_or_lt with rfl | Q0
  · rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by norm_num), ENNReal.mul_top (by simp [d0])]; exact le_top
  obtain ⟨u, rfl⟩ : ∃ u, d = u * Q := ⟨d / Q, by field_simp⟩
  have u0 : 0 < u := (mul_pos_iff_of_pos_right Q0).1 d0
  rw [show Q + u * Q = (1 + u) * Q by ring, term_eq _ (by positivity) Q0]
  refine ENNReal.ofReal_le_ofReal ?_
  have b := pow_le_pow_left₀ (by positivity) (one_add_mul_le_pow (show -2 ≤ u by linarith) 8192) 2
  rw [← pow_mul] at b
  refine le_trans ?_ (mul_le_mul_of_nonneg_right b Q0.le)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left Q1 (show 0 ≤ u ^ 2 * Q by positivity)]
/-- The sum splits into the term of none and the terms of the values. -/
theorem renyi_option {β : Type} [Inhabited β] (a : ℝ) (p p' : PMF (Option β)) : renyi a p p' = p none ^ a * p' none ^ (1 - a) +
    (Option.isSome <$> p) true ^ a * (Option.isSome <$> p') true ^ (1 - a) * renyi a (sure p) (sure p') := by
  rw [renyi_eq_sum, renyi_eq_sum, tsum_option, ← ENNReal.tsum_mul_left]
  refine congrArg _ (tsum_congr fun b => ?_)
  rw [← mul_sure, ← mul_sure, ENNReal.mul_rpow_of_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ENNReal.mul_rpow_of_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  ring
theorem one_le_terms {β : Type} {a : ℝ} (ha : 1 < a) (p p' : PMF (Option β)) : 1 ≤ p none ^ a * p' none ^ (1 - a) +
    (Option.isSome <$> p) true ^ a * (Option.isSome <$> p') true ^ (1 - a) := by
  have := one_le_renyi ha (Option.isSome <$> p) (Option.isSome <$> p')
  rwa [renyi_eq_sum, tsum_fintype, Fintype.sum_bool, isSome_false, isSome_false, add_comm] at this
theorem exists_real (p : PMF Bool) : ∃ S : ℝ, 0 ≤ S ∧ S ≤ 1 ∧ p true = .ofReal S :=
  ⟨_, ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _),
    (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm⟩
/-- The chance t Q lies near the chance Q. -/
theorem near {t Q x : ℝ} (t0 : 0 ≤ t) (Q0 : 0.05 ≤ Q) (Q1 : Q ≤ 1) (x0 : 0 ≤ x) (x1 : x ≤ 1 / 2 ^ 60)
    (h : ENNReal.ofReal (1 - t * Q) ^ ((16384 : ℕ) : ℝ) * ENNReal.ofReal (1 - Q) ^ (1 - ((16384 : ℕ) : ℝ)) + .ofReal (t ^ 16384 * Q) ≤
      .ofReal (1 + x)) : 1 - 0.0009 / 16384 ≤ t := by
  by_contra c
  have d0 : 0.05 * (0.0009 / 16384) ≤ Q * (1 - t) := mul_le_mul Q0 (by linarith) (by norm_num) (by linarith)
  have d1 : 0 < Q * (1 - t) := lt_of_lt_of_le (by norm_num) d0
  have s := square_le (sub_nonneg.2 Q1) (by linarith) d1
  rw [show 1 - Q + Q * (1 - t) = 1 - t * Q by ring] at s
  replace h := (add_le_add_left s _).trans h
  have b := one_add_mul_le_pow (show -2 ≤ t - 1 by linarith) 16384
  rw [add_sub_cancel] at b
  replace b := mul_le_mul_of_nonneg_right b (show 0 ≤ Q by linarith)
  have Q2 := sub_nonneg.2 Q1
  rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg (pow_nonneg t0 _) (by linarith)), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have e := pow_le_pow_left₀ (by norm_num) (mul_le_mul_of_nonneg_left d0 (show (0 : ℝ) ≤ 8192 by norm_num)) 2
  push_cast at b
  have : (8192 * (Q * (1 - t))) ^ 2 ≤ x := by linarith
  norm_num at e x1
  linarith
end Sure
open Sure

theorem conditioned : Conditioned := by
  intro β _ p p' x γ x0 x1 γ0 h keep
  rw [show (2 ^ 14 : ℝ) = ((16384 : ℕ) : ℝ) by norm_num] at h ⊢
  have one := one_le_terms (a := ((16384 : ℕ) : ℝ)) (by norm_num) p p'
  have big := one_le_renyi (a := ((16384 : ℕ) : ℝ)) (by norm_num) (sure p) (sure p')
  rw [renyi_option] at h
  generalize renyi _ (sure p) (sure p') = ρ at h big ⊢
  rw [none_eq_sub, none_eq_sub] at h one
  obtain ⟨S, S0, S1, eS⟩ := exists_real (Option.isSome <$> p)
  obtain ⟨Q, Q0, Q1, eQ⟩ := exists_real (Option.isSome <$> p')
  rw [eS, eQ] at h one
  rw [eQ, ENNReal.ofReal_le_ofReal_iff Q0] at keep
  have γp : 0 < γ := lt_of_lt_of_le (by norm_num) γ0
  have Qp : 0 < Q := γp.trans_le keep
  obtain ⟨t, rfl⟩ : ∃ t, S = t * Q := ⟨S / Q, by field_simp⟩
  have t0 : 0 ≤ t := nonneg_of_mul_nonneg_left S0 Qp
  have sub {y : ℝ} (y0 : 0 ≤ y) : 1 - ENNReal.ofReal y = .ofReal (1 - y) := by rw [ENNReal.ofReal_sub _ y0, ENNReal.ofReal_one]
  rw [term_eq _ t0 Qp, sub S0, sub Q0] at h one
  have ht := near t0 (γ0.trans keep) Q1 x0 x1 ((add_le_add_right (le_mul_of_one_le_right' big) _).trans h)
  refine ⟨?_, by rw [eS]; exact (ENNReal.ofReal_pos.2 (mul_pos (lt_of_lt_of_le (by norm_num) ht) Qp)).ne'⟩
  have b := one_add_mul_le_pow (show -2 ≤ t - 1 by linarith) 16384
  rw [add_sub_cancel] at b
  have c : γ ≤ 1.001 * (t ^ 16384 * Q) := by
    have : 1 ≤ 1.001 * t ^ 16384 := by push_cast at b; linarith
    nlinarith
  generalize t ^ 16384 * Q = K at h one c
  generalize ENNReal.ofReal (1 - t * Q) ^ ((16384 : ℕ) : ℝ) * ENNReal.ofReal (1 - Q) ^ (1 - ((16384 : ℕ) : ℝ)) = T at h one
  have K0 : 0 < K := by linarith
  have l : T + .ofReal K * ρ ≤ T + .ofReal K * .ofReal (1 + 1.001 * x / γ) := by
    refine h.trans ?_
    rw [ENNReal.ofReal_add zero_le_one x0, ENNReal.ofReal_one]
    refine (add_le_add_left one _).trans ?_
    rw [add_assoc, ← ENNReal.ofReal_add K0.le x0, ← ENNReal.ofReal_mul K0.le]
    refine add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _
    rw [mul_add, mul_one, add_le_add_iff_left, ← mul_div_assoc, le_div_iff₀ γp]
    nlinarith
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 K0).ne' ENNReal.ofReal_ne_top).1
    ((ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans h))).1 l)
end Ogive.Ints
