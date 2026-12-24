import Block.Joined.Proof.Game.Drawn
import Block.Proof.Composed
/-! # The bound of the joined game in numbers -/
noncomputable section
namespace Block.Joined
open Common Common.Threshold Moulin Classical
open MoulinBlock.Engine (factor soundnessError)
open MoulinTracked.Signer (toLattices toForgery)

theorem sum_le {r d n E : ℕ} {q : ℝ} (hb : Below r q d) (hn : n ≤ 2 ^ r) (hE : 128 ≤ E) {T H y x f : ℝ} (h0 : 0 ≤ H) (y0 : 0 ≤ y) (hx : x ≤ 0.81 / 2 ^ 71)
    (h : f ≤ T + soundnessError n + factor n * (H + (y + 1.05 / 2 ^ E + x))) : f ≤ T + q * (H + y) + 1 / 2 ^ d := by
  have l : (1.05 : ℝ) / 2 ^ E ≤ 1.05 / 2 ^ 128 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ one_le_two hE)
  obtain ⟨a, b⟩ := hb n hn 0 (Nat.zero_le _) (1.05 / 2 ^ E + x) ((add_le_add l hx).trans (by norm_num))
  have c : (0 : ℝ) < factor n := Real.exp_pos _
  have g : factor n * (H + y) ≤ q * (H + y) := mul_le_mul_of_nonneg_right a (add_nonneg h0 y0)
  have k : 0 ≤ factor n * (n * 2 ^ (-135 : ℝ)) := by positivity
  rw [Nat.cast_zero, zero_div, zero_add, mul_add] at b
  rw [add_assoc y, ← add_assoc H, mul_add] at h
  generalize factor n * (1.05 / 2 ^ E + x) = u, factor n * (n * 2 ^ (-135 : ℝ)) = v, factor n * (H + y) = w, q * (H + y) = z, (1 : ℝ) / 2 ^ d = o at *
  linarith
attribute [local irreducible] layout handed redrawn MoulinBlock.Engine.crs reduce Law.Calls
theorem inNumbers (hS : ToScheme) [Params] {N E r d : ℕ} {κ e q : ℝ} (hq : Below r q d) (hN : N ≤ 2 ^ 64) (hE : 128 ≤ E) (hκ : 0 ≤ κ)
    (h : Block.InNumbers N κ e E) : InNumbers N κ e r q d := fun Q Z C R n A k M ok hn hr hb ha h1 h2 h3 hk => by
  have c := counted Q Z C R n A k M h2 h3
  obtain ⟨s, s'⟩ := h Q C (reduce Q n A) k M hr hb ha ⟨h1, by norm_num, by norm_num, c.1, c.2, by omega⟩ hk
  have x := extra_le Q k M h1 hr (hb.trans hN) ha hk
  have h0 : 0 ≤ (drawn Q false Z C R).hidingTerms (rules n) (admitted A) :=
    add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (add_nonneg (add_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)) (by positivity)
  have f0 : 0 ≤ toForgery Q.signer (reduction Q C (reduce Q n A)) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  exact ⟨sum_le hq hn hE h0 (mul_nonneg hκ (Real.rpow_nonneg (MoulinTracked.Signer.positive _ _) _)) x ((hS Q Z C R n A ok).trans (total_mono s)),
    sum_le hq hn hE h0 (mul_nonneg hκ (Real.rpow_nonneg (by positivity) _)) x ((hS Q Z C R n A ok).trans (total_mono s'))⟩
theorem figure (hS : ToScheme) (h : Block.Figure) : Figure :=
  ⟨⟨@inNumbers hS .small _ _ _ _ _ _ _ small.1 (by norm_num) (by norm_num) (by norm_num) h.1.1,
    @inNumbers hS .small _ _ _ _ _ _ _ small.2 le_rfl (by norm_num) (by norm_num) h.1.2⟩,
    @inNumbers hS .large _ _ _ _ _ _ _ small.1 (by norm_num) le_rfl (by norm_num) h.2.1,
    @inNumbers hS .large _ _ _ _ _ _ _ small.2 le_rfl (by norm_num) (by norm_num) h.2.2⟩
end Block.Joined
