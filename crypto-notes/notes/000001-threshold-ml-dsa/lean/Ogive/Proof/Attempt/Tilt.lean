import Ogive.Proof.Attempt.Cosets
/-! # The tilt of a nonce by its score, and integer shifts of a coset -/
noncomputable section
namespace Ogive
open Classical Function Common Real
open Finset hiding image
open scoped ENNReal
open Rime.Constants (wide Good ec eps onCoset RealPair ix sum_ix ix_inl ix_inr)
open Rime.Lemmas.Ring (blk blk_inl blk_inr)
open Rime.Lemmas.Hybrids (Nd rho nsq)
open AllLive (wt shift)
variable {h V : ℕ}

theorem nsq_eq (hh : 0 < h) (hV : 0 < V) (m : RealPair) (y : Pair) :
    nsq (blk 6 5 √(h * (32 * V) : ℝ) √(h * V : ℝ)) (fun i => ((ix y i : ℤ) : ℝ) - ix m i) =
      ∑ i, (y.1 i - m.1 i) ^ 2 / (h * (32 * V)) + ∑ p, (y.2 p - m.2 p) ^ 2 / (h * V) := by
  simp only [nsq, sum_ix, ix_inl, ix_inr, blk_inl, blk_inr, Equiv.apply_symm_apply, div_pow]
  rw [sq_sqrt (by positivity), sq_sqrt (by positivity)]
theorem bell_tilt (hV : 0 < V) (c : Rime.Challenge) (X y : Pair) :
    bell 1 V 0 y * exp (-(wt y (shift c X) / (96 * V) + wt (shift c X) (shift c X) / (576 * V))) = bell 1 V (third c X) y := by
  have : (V : ℝ) ≠ 0 := by positivity
  rw [bell_eq, bell_eq, Nd, Nd, rho, rho, mul_assoc, ← exp_add, nsq_eq one_pos hV, nsq_eq one_pos hV]
  refine congrArg (_ * exp ·) ?_
  simp only [wt, shift, third, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, sub_zero]
  push_cast
  have a : ∑ i, ((y.1 i : ℝ) - -(scale c X.1 i : ℤ) / 3) ^ 2 / (1 * (32 * V)) = ∑ i, (y.1 i : ℝ) ^ 2 / (1 * (32 * V)) +
      2 * ((∑ i, (y.1 i : ℝ) * (scale c X.1 i : ℤ)) / (96 * V) + (∑ i, ((scale c X.1 i : ℤ) : ℝ) * (scale c X.1 i : ℤ)) / (576 * V)) := by
    simp only [sum_div, mul_sum, mul_add, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by field_simp; ring
  have b : ∑ i, ((y.2 i : ℝ) - -(scale c X.2 i : ℤ) / 3) ^ 2 / (1 * V) = ∑ i, (y.2 i : ℝ) ^ 2 / (1 * V) +
      64 * ((∑ i, (y.2 i : ℝ) * (scale c X.2 i : ℤ)) / (96 * V) + (∑ i, ((scale c X.2 i : ℤ) : ℝ) * (scale c X.2 i : ℤ)) / (576 * V)) := by
    simp only [sum_div, mul_sum, mul_add, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by field_simp; ring
  rw [a, b]; ring
theorem tilts : Tilts := fun ρ A c X y hV G hA => by
  have V0 : 0 < ρ.V := lt_trans (by norm_num) hV
  have hi : high ≠ 0 := fun z => low_ne_zero (nonpos_iff_eq_zero.1 (z ▸ (cosetSum_mem hA le_rfl hV.le 0 0).1.trans (cosetSum_mem hA le_rfl hV.le 0 0).2))
  have e0 : ENNReal.ofReal ec ≠ 0 := fun z => hi (by rw [high_eq, z, zero_mul])
  have e : low⁻¹ = .ofReal ec * high⁻¹ := by
    rw [high_eq, ENNReal.mul_inv (.inl e0) (.inl ENNReal.ofReal_ne_top), ← mul_assoc, ENNReal.mul_inv_cancel e0 ENNReal.ofReal_ne_top, one_mul]
  refine (mul_le_mul_left (nonceMass ρ A y hV G hA).2 _).trans ?_
  rw [(onCoset_apply one_pos V0 _ _).1, ind_pos rfl, one_mul, ← inv_low, e, ← bell_tilt V0, ENNReal.ofReal_mul (bell_pos one_pos V0 _ _).le]
  refine le_trans (le_of_eq (by ring)) (mul_le_mul_right (mul_le_mul_right
    (ENNReal.inv_le_inv.2 (cosetSum_mem hA le_rfl hV.le (third c X) (image A y)).2) _) _)

theorem bell_move (m : RealPair) (x y : Pair) :
    bell h V (m + (fun e => (x.1 e : ℝ), fun e => (x.2 e : ℝ))) (y + x) = bell h V m y := by
  rw [bell_eq, bell_eq]
  refine congrArg _ (funext fun i => ?_)
  cases i <;> simp
theorem moves : Moves := fun A h V m x w hh hV => by
  have s : cosetSum A h V (m + (fun e => (x.1 e : ℝ), fun e => (x.2 e : ℝ))) (w + image A x) = cosetSum A h V m w := by
    rw [cosetSum, cosetSum, ← (Equiv.addRight x).tsum_eq]
    exact tsum_congr fun y => by simp only [Equiv.coe_addRight, image_add, add_left_inj, bell_move]
  refine PMF.ext fun z => ?_
  obtain ⟨y, rfl⟩ := (Equiv.addRight x).surjective z
  refine (Rime.Constants.map_inj_apply (Equiv.addRight x).injective _ y).trans ?_
  simp only [(onCoset_apply hh hV _ _).1, s, Equiv.coe_addRight, image_add, add_left_inj, bell_move]
end Ogive
