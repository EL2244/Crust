import Ml87.Glaze.Joined.Proof.Check.Listing
import Ml87.Glaze.Centred.Game.Proof.Heavy.Top
import Ml87.Glaze.Joined.Proof.Heavy.Control
-- A copy of `Glaze.Joined.Proof.Heavy.Main` at the constants of ML-DSA-87.
/-! # The claims on heavy draws -/
noncomputable section
namespace Glaze.Game.Joined.Heavy
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Pingo.Scores
open Finset hiding image
open scoped ENNReal RealInnerProductSpace
open Game.Heavy (Under small_eq covers_of)
set_option exponentiation.threshold 600
variable {L : Line} {ι : Type} [Fintype ι]

theorem lost_le {M : ℝ≥0∞} (h : M ≤ .ofReal (2⁻¹ ^ 63)) : M * (29 * 2⁻¹ ^ 215) ≤ 2⁻¹ ^ 273 := by
  refine (mul_le_mul_left h _).trans ?_
  rw [small_eq, small_eq, ← ENNReal.ofReal_ofNat 29, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
/-- In each case a round lies under the weights. -/
theorem under_all (hL : L ∈ lines) (C : Finset ι) {h : ℕ} (e) (c : Chal) (crew : L.Crew C h) :
    ∃ M ≤ ENNReal.ofReal (2⁻¹ ^ 63), Under (oneRound L C e c h) M (weight L C e c h) (29 * 2⁻¹ ^ 215) := by
  by_cases p : ∃ ω : ι → Twist .spec, Provable L C e ω c
  · obtain ⟨ω, p⟩ := p
    exact under_round C e c hL crew fun l hl => let ⟨x, hx, q⟩ := p l hl; ⟨x, hx, q.2.1.1, q.2.2.1.2, q.2.2.2.1⟩
  · have z (x : (ι → Twist .spec) × ℤ) : weight L C e c h x = 0 := by rw [weight, if_neg fun q => p ⟨_, q⟩, mul_zero]
    exact ⟨0, zero_le, fun x => by rw [zero_mul, z], by simp [z]⟩

theorem accepts : Accepts := fun _ hL C _ e c crew _ =>
  let ⟨M, le, u⟩ := under_all hL C e c crew
  ⟨M, le.trans_eq (small_eq _).symm, u.1, u.2.trans ((mul_add ..).trans_le (add_le_add_right (lost_le le) _))⟩

theorem serves : Serves := fun L hL Z _ _ r ch z => ⟨by have : 0 ≤ Z - 1 := le_trans (by positivity) z; positivity, fun C h e c crew f => by
  have z0 : 0 ≤ Z - 1 := le_trans (by positivity) z
  obtain ⟨M, le, u⟩ := under_all hL C e c crew
  have ab : ENNReal.ofReal (2⁻¹ ^ 11) + .ofReal (1 - 2⁻¹ ^ 11) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), add_sub_cancel, ENNReal.ofReal_one]
  obtain ⟨spill, cover, sum⟩ := u.covers (ne_top_of_le_ne_top ENNReal.ofReal_ne_top le) (ch.lack C h e c crew f) ab ((mul_le_mul_left le _).trans (by
    rw [← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (le_trans (by norm_num) z))) _ r
  refine ⟨spill, cover, sum.trans ((add_le_add_right (lost_le le) _).trans_eq ?_)⟩
  rw [small_eq, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul z0, ← ENNReal.ofReal_add (by positivity) (by positivity)]⟩

theorem tolerates : Tolerates := fun L hL Z Z₀ _ _ once last r ch z room near => by
  have z0 : 0 ≤ Z₀ - 1 := le_trans (by positivity) z
  have z1 : 0 ≤ Z - 1 := le_trans (by positivity) room
  refine ⟨by positivity, fun C h e c crew f => ?_⟩
  obtain ⟨M, le, u⟩ := under_all hL C e c crew
  have ab : ENNReal.ofReal (2⁻¹ ^ 12) + .ofReal (1 - 2⁻¹ ^ 12) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), add_sub_cancel, ENNReal.ofReal_one]
  have k : (1 + 2⁻¹ ^ 11 : ℝ≥0∞) = .ofReal (1 + 2⁻¹ ^ 11) := by rw [ENNReal.ofReal_add zero_le_one (by norm_num), ENNReal.ofReal_one, small_eq]
  have ε : M * 2⁻¹ ^ 212 ≤ .ofReal (2⁻¹ ^ 273) := (mul_le_mul_left le _).trans (by
    rw [small_eq, ← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by norm_num))
  obtain ⟨spill, cover, sum⟩ := covers_of (W := .ofReal (Z - 1))
    (u.rest_of (ne_top_of_le_ne_top ENNReal.ofReal_ne_top le) (near C h e c crew f).1) (by
      refine (mul_le_mul_right (near C h e c crew f).2 _).trans ?_
      calc _ = (1 + 2⁻¹ ^ 11) * ((1 + 2⁻¹ ^ 11) * (M * ∑' x, oneRound L C e c h (some x)) + M * 2⁻¹ ^ 212) := by ring
        _ ≤ (1 + 2⁻¹ ^ 11) * ((1 + 2⁻¹ ^ 11) * .ofReal (Z₀ - 1) + .ofReal (2⁻¹ ^ 273)) := by
          gcongr; exact u.accepted.trans (ch.lack C h e c crew f)
        _ ≤ _ := by
          rw [k, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by norm_num at z room ⊢; linarith)) ab (by
      refine (mul_le_mul_left (mul_le_mul_left le _) _).trans ?_
      rw [k, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num at z room ⊢; linarith)) (last C e c h) r
  refine ⟨spill, cover, sum.trans ((add_le_add_right (add_le_add (lost_le le) ε) _).trans_eq ?_)⟩
  rw [small_eq, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul z1, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2; norm_num

theorem capped {r : ℕ} (h : 2 ^ 19 ≤ r) {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 2⁻¹ ^ 71) : y * (1 - 2⁻¹ ^ 11) ^ r + 2⁻¹ ^ 273 ≤ 2⁻¹ ^ 272 := by
  have a : (1 - 2⁻¹ ^ 11 : ℝ) ^ r ≤ (1 - 2⁻¹ ^ 11) ^ (2 ^ 11 * 256) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have b : (1 - 2⁻¹ ^ 11 : ℝ) ^ 2 ^ 11 ≤ 2⁻¹ := by
    refine (pow_le_pow_left₀ (by norm_num) (one_sub_le_exp_neg _) _).trans ?_
    rw [← exp_nat_mul, show ((2 ^ 11 : ℕ) : ℝ) * -(2⁻¹ ^ 11) = -1 by norm_num, exp_neg]
    exact inv_anti₀ two_pos (by linarith [add_one_le_exp (1 : ℝ)])
  rw [pow_mul] at a
  have := mul_le_mul y1 (a.trans (pow_le_pow_left₀ (by positivity) b 256)) (by positivity) (by positivity)
  generalize y * (1 - 2⁻¹ ^ 11 : ℝ) ^ r = x at *
  norm_num at this ⊢; linarith
theorem specifies : Specifies := fun ρ hρ l hl _ _ r Z tail fail hr ch z0 z1 t => by
  obtain ⟨-, s⟩ := serves _ (Check.lineAt_mem hρ hl t) Z tail fail r (ch _ (Check.lineAt_mem hρ hl t)) z0
  exact ⟨by positivity, fun C h e c crew f => let ⟨spill, cover, sum⟩ := s C h e c crew f
    ⟨spill, cover, sum.trans (ENNReal.ofReal_le_ofReal (capped hr (le_trans (by positivity) z0) z1))⟩⟩

end Glaze.Game.Joined.Heavy
