import Graupel.Proof.BindDraw
import Graupel.Proof.BindUnion
import Graupel.Reshare.Statement.ZeroRows
open Graupel.Proof.Bind
noncomputable section
namespace Graupel.Reshare.ZeroRows
open Classical Finset Graupel.Reshare.Range Graupel.Proof.Bind
open Common (unif each mean ind)
open scoped ENNReal

theorem draws : SpreadOften := by
  refine le_trans (chance_mono _ (E' := fun c1 => ∃ (i : Fin 6) (φ : Slot i), ∀ r, φ (c1 r) = 0) fun c1 _ h => by
    simpa only [Spread, not_forall, not_exists, not_not] using h) ((chance_exists _ _).trans ((sum_le_sum fun i _ =>
      (chance_exists_le _ _ ((primes i : ℝ≥0∞)⁻¹ ^ 3) fun φ => ?_).trans (by rw [card_slot])).trans ?_))
  · exact each_earlier half _ 3 (fun _ _ c => φ c = 0) (fun _ _ _ _ => rfl) fun _ _ => (slot_chance i φ _).le
  rw [← mul_sum]
  refine (mul_le_mul_right (sum_inv_le 3 469 (10 ^ 27) (by norm_num) (by decide +kernel)) _).trans (le_trans (le_of_eq ?_)
    (div_le_rpow (15360 * 469) (10 ^ 27) 334 5 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)))
  rw [← mul_div_assoc]; norm_cast

theorem further : Cancels := fun c1 y spread zero => eq_zero_of_slots y fun i φ => by
  obtain ⟨r, hr⟩ := spread i φ
  have := congrArg φ (zero r)
  rw [map_mul, map_zero] at this
  exact (mul_eq_zero.1 this).resolve_left hr

theorem three_eq (e : ℝ) : (64 * (2 : ℝ≥0∞) ^ e) ^ 3 = 2 ^ ((6 + e) * 3) := by
  rw [show (64 : ℝ≥0∞) = 2 ^ ((6 : ℕ) : ℝ) by rw [ENNReal.rpow_natCast]; norm_num, ← ENNReal.rpow_add _ _ (by simp) (by simp),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
theorem one_shift {B : ℕ} (hB : (B : ℝ) ≤ 2 ^ (92.01 : ℝ)) (n : ℕ) (y : RQ) :
    chance (each n fun _ => half) (fun c1 => (∀ r, Proof.Bind.Small B (c1 r * y)) ∧ ∃ r, c1 r * y ≠ 0) ≤
      (64 * 2 ^ (-66.08 * 15360 : ℝ)) ^ n := by
  by_cases hI : ∀ z ∈ Ideal.span {y}, Proof.Bind.Small B z → z = 0
  · exact chance_never _ (fun c1 ⟨h, r, h0⟩ => h0 (hI _ (Ideal.mem_span_singleton'.2 ⟨_, rfl⟩) (h r))) _
  refine (chance_mono _ fun c1 _ h r => ⟨1, le_rfl, by norm_num, by simpa only [Nat.cast_one, one_mul] using h.1 r⟩).trans
    (each_earlier half _ n (fun _ _ c => Multiple B (c * y)) (fun _ _ _ _ => rfl) fun _ _ => ?_)
  rw [half_eq]
  exact multiple_chance hB (AddMonoidHom.mulRight y) _ (fun _ => Ideal.mem_span_singleton') hI
theorem rare : Rare := by
  intro B hB
  refine (chance_exists_le _ _ _ (one_shift hB 3)).trans ?_
  rw [card_RQ, three_eq]
  exact (mul_le_rpow (nat_pow_le modulus.2.2.2.2.2 15360) le_rfl).trans
    (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
theorem bound_le : ((2 ^ 92 + 2 ^ 22 : ℕ) : ℝ) ≤ 2 ^ (92.01 : ℝ) :=
  nat_le_rpow _ 9201 100 (by norm_num) (by norm_num) (by decide +kernel)
end Graupel.Reshare.ZeroRows
