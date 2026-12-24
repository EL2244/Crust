import Ml87.Glaze.Centred.Game.Proof.Heavy.Join
import Ml87.Glaze.Centred.Game.Proof.Heavy.Control
import Ml87.Glaze.Centred.Game.Proof.Figures.All
import Ml87.Glaze.Centred.Pingo.Scores.Proof.Twist.Top
-- A copy of `Glaze.Centred.Game.Proof.Heavy.Top` at the constants of ML-DSA-87.
/-! # The claims on heavy draws -/
noncomputable section
namespace Glaze.Game.Heavy
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Pingo.Scores
open Finset hiding image
open scoped ENNReal RealInnerProductSpace
set_option exponentiation.threshold 600

theorem small_eq (n : ℕ) : (2⁻¹ ^ n : ℝ≥0∞) = .ofReal (2⁻¹ ^ n) := by
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
theorem lost_le {M : ℝ≥0∞} (h : M ≤ .ofReal (2 ^ 11 * (0.23 / 2 ^ 72))) : M * (29 * 2⁻¹ ^ 215) ≤ 2⁻¹ ^ 273 := by
  refine (mul_le_mul_left h _).trans ?_
  rw [small_eq, small_eq, ← ENNReal.ofReal_ofNat 29, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
/-- In each case a round lies under the weights. -/
theorem under_all {ρ : Row} (hρ : ρ ∈ rows) (C : Finset (Party ρ)) {h : ℕ} (e) (c : Chal) (h1 : ρ.fewest ≤ h) (hm : h ≤ ρ.m) (hT : h + #C = ρ.T') :
    ∃ M ≤ ENNReal.ofReal (2 ^ 11 * (0.23 / 2 ^ 72)), Under (oneRound C e c h) M (weight C e c h) (29 * 2⁻¹ ^ 215) := by
  by_cases p : ∃ ω : Party ρ → Twist .spec, Provable C e ω c
  · obtain ⟨ω, p⟩ := p
    exact under_round C e c hρ h1 hm hT fun l hl => let ⟨x, hx, q⟩ := p l hl; ⟨x, hx, q.2.2.1, q.2.2.2.1⟩
  · have z (x : (Party ρ → Twist .spec) × ℤ) : weight C e c h x = 0 := by rw [weight, if_neg fun q => p ⟨_, q⟩, mul_zero]
    exact ⟨0, zero_le, fun x => by rw [zero_mul, z], by simp [z]⟩

theorem accepts' : Accepts := fun _ hρ C _ e c h1 hm hT _ =>
  let ⟨M, le, u⟩ := under_all hρ C e c h1 hm hT
  ⟨M, le, u.1, u.2.trans ((mul_add ..).trans_le (add_le_add_right (lost_le le) _))⟩

theorem serves' : Serves := fun ρ hρ L => ⟨by positivity, fun C h e c h1 hm hT f => by
  obtain ⟨M, le, u⟩ := under_all hρ C e c h1 hm hT
  have w := (Qty.figured _ specNearHaar ρ hρ).lack C h e c h1 hm hT f
  have ab : ENNReal.ofReal (2⁻¹ ^ 11) + .ofReal (1 - 2⁻¹ ^ 11) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), add_sub_cancel, ENNReal.ofReal_one]
  obtain ⟨spill, cover, sum⟩ := u.covers (ne_top_of_le_ne_top ENNReal.ofReal_ne_top le) w ab ((mul_le_mul_left le _).trans_eq (by
    rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; norm_num)) (plain ρ .spec h) L
  refine ⟨spill, cover, sum.trans ((add_le_add_right (lost_le le) _).trans_eq ?_)⟩
  rw [small_eq, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    add_sub_cancel_left]⟩

theorem room {ρ : Row} (hρ : ρ ∈ rows) (C : Finset (Party ρ)) {h : ℕ} (e) (c : Chal) (h1 : ρ.fewest ≤ h) (hm : h ≤ ρ.m) (hT : h + #C = ρ.T') :
    ∑' x, weight (R := .spec) C e c h x ≤ .ofReal (0.2295 / 2 ^ 72) :=
  let ⟨_, _, _, _, hb, ht, l0, _, _, all⟩ := Qty.computed ρ hρ
  Qty.lack_le Qty.covered Qty.lackMass Qty.inversion specNearHaar hρ hb ht l0 C e c ((Nat.le_add_left ..).trans h1) hm hT (all h h1 hm).1
theorem tolerates' : Tolerates := fun ρ hρ once last near L => ⟨by positivity, fun C h e c h1 hm hT f => by
  obtain ⟨M, le, u⟩ := under_all hρ C e c h1 hm hT
  have ab : ENNReal.ofReal (2⁻¹ ^ 12) + .ofReal (1 - 2⁻¹ ^ 12) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), add_sub_cancel, ENNReal.ofReal_one]
  have k : (1 + 2⁻¹ ^ 11 : ℝ≥0∞) = .ofReal (1 + 2⁻¹ ^ 11) := by rw [ENNReal.ofReal_add zero_le_one (by norm_num), ENNReal.ofReal_one, small_eq]
  have ε : M * 2⁻¹ ^ 212 ≤ .ofReal (2⁻¹ ^ 273) := (mul_le_mul_left le _).trans (by
    rw [small_eq, ← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by norm_num))
  obtain ⟨spill, cover, sum⟩ := covers_of (W := .ofReal (1 + 0.23 / 2 ^ 72 - 1))
    (u.rest_of (ne_top_of_le_ne_top ENNReal.ofReal_ne_top le) (near C h e c h1 hm hT f).1) (by
      refine (mul_le_mul_right (near C h e c h1 hm hT f).2 _).trans ?_
      calc _ = (1 + 2⁻¹ ^ 11) * ((1 + 2⁻¹ ^ 11) * (M * ∑' x, oneRound C e c h (some x)) + M * 2⁻¹ ^ 212) := by ring
        _ ≤ (1 + 2⁻¹ ^ 11) * ((1 + 2⁻¹ ^ 11) * .ofReal (0.2295 / 2 ^ 72) + .ofReal (2⁻¹ ^ 273)) := by
          gcongr; exact u.accepted.trans (room hρ C e c h1 hm hT)
        _ ≤ _ := by
          rw [k, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by norm_num)) ab (by
      refine (mul_le_mul_left (mul_le_mul_left le _) _).trans ?_
      rw [k, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)) (last C e c h) L
  refine ⟨spill, cover, sum.trans ((add_le_add_right (add_le_add (lost_le le) ε) _).trans_eq ?_)⟩
  rw [small_eq, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), add_sub_cancel_left]
  congr 2; norm_num⟩

theorem CoversUpTo.mono {ρ : Row} {R : Rotation} {Z s s' : ℝ} {heavy} (h : CoversUpTo (ρ := ρ) (R := R) Z s heavy) (l : s ≤ s') :
    CoversUpTo Z s' heavy := ⟨h.1.trans l, fun C k e c a b d f =>
  let ⟨spill, cover, sum⟩ := h.2 C k e c a b d f; ⟨spill, cover, sum.trans (ENNReal.ofReal_le_ofReal l)⟩⟩
theorem capped {L : ℕ} (h : 2 ^ 19 ≤ L) : (0.23 / 2 ^ 72 * (1 - 2⁻¹ ^ 11) ^ L + 2⁻¹ ^ 273 : ℝ) ≤ 1 / 2 ^ 272 := by
  have a : (1 - 2⁻¹ ^ 11 : ℝ) ^ L ≤ (1 - 2⁻¹ ^ 11) ^ (2 ^ 11 * 256) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have b : (1 - 2⁻¹ ^ 11 : ℝ) ^ 2 ^ 11 ≤ 2⁻¹ := by
    refine (pow_le_pow_left₀ (by norm_num) (one_sub_le_exp_neg _) _).trans ?_
    rw [← exp_nat_mul, show ((2 ^ 11 : ℕ) : ℝ) * -(2⁻¹ ^ 11) = -1 by norm_num, exp_neg]
    exact inv_anti₀ two_pos (by linarith [add_one_le_exp (1 : ℝ)])
  rw [pow_mul] at a
  have := a.trans (pow_le_pow_left₀ (by positivity) b 256)
  generalize (1 - 2⁻¹ ^ 11 : ℝ) ^ L = x at *
  nlinarith

theorem specifies' : Specifies := fun _ hρ _ _ L n hL on dealer caps s => ⟨hρ, on, specNearHaar, dealer, fun t => by
  rw [show n.Z = 1 + 0.23 / 2 ^ 72 from caps.figures.1]
  exact CoversUpTo.mono (serves' _ (on t) L) ((capped hL).trans (by rwa [one_div, ← inv_pow])), caps⟩
theorem capped' {L : ℕ} (h : 2 ^ 20 ≤ L) : (0.23 / 2 ^ 72 * (1 - 2⁻¹ ^ 12) ^ L + 2⁻¹ ^ 272 : ℝ) ≤ 2⁻¹ ^ 271 := by
  have a : (1 - 2⁻¹ ^ 12 : ℝ) ^ L ≤ (1 - 2⁻¹ ^ 12) ^ (2 ^ 12 * 256) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have b : (1 - 2⁻¹ ^ 12 : ℝ) ^ 2 ^ 12 ≤ 2⁻¹ := by
    refine (pow_le_pow_left₀ (by norm_num) (one_sub_le_exp_neg _) _).trans ?_
    rw [← exp_nat_mul, show ((2 ^ 12 : ℕ) : ℝ) * -(2⁻¹ ^ 12) = -1 by norm_num, exp_neg]
    exact inv_anti₀ two_pos (by linarith [add_one_le_exp (1 : ℝ)])
  rw [pow_mul] at a
  have := a.trans (pow_le_pow_left₀ (by positivity) b 256)
  generalize (1 - 2⁻¹ ^ 12 : ℝ) ^ L = x at *
  nlinarith
theorem specifiesNear' : SpecifiesNear := fun _ hρ _ once last near _ L n hL on dealer caps s => ⟨hρ, on, specNearHaar, dealer, fun t => by
  rw [show n.Z = 1 + 0.23 / 2 ^ 72 from caps.figures.1]
  exact CoversUpTo.mono (tolerates' _ (on t) (once t) (last t) (near t) L) ((capped' hL).trans s), caps⟩
theorem withSampler_of (hU : Unforgeable) (hP : Printed) : WithSampler := by
  intro ρ hρ Δ rules L hL Γ C n Qr U j A on dealer caps sub cnt cap B
  let n' : Numbers := {n with spill := 1 / 2 ^ 272}
  have sp : Γ.Specified n' := specifies' ρ hρ Δ rules L n' hL on dealer ⟨caps.1, caps.2⟩ (by rw [inv_pow, ← one_div])
  refine ⟨?_, (hU Γ C n' Qr U j A sp sub cnt).2⟩
  rw [← mul_one_div (n.Qa : ℝ) (2 ^ 272)]
  exact hP Γ C n' Qr U j A sp sub cnt cap

theorem plainFails' : PlainFails := plain_fails specNearHaar (List.getElem_mem _) rfl rfl rfl rfl
  ((List.getElem_map (l := table) (i := 10) (h := by decide) fun ρ => (ρ.m₀, ρ.b, ρ.half, ρ.start)).symm.trans (by simp only [Qty.derived.1]; rfl))

end Glaze.Game.Heavy
