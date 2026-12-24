import Ml87.Glaze.Centred.Game.Statement.Terms
import Ml87.Glaze.Common.Tools.StatDistBind
-- A copy of `Glaze.Centred.Game.Proof.Near` at the constants of ML-DSA-87.
/-! # A heavy draw that covers the weights up to a small remainder lies near one that covers them -/
noncomputable section
namespace Glaze.Game.Near
open Common hiding Vec
open Classical JointTest
open Finset hiding image
open scoped ENNReal

/-- Weights `w` of total at most `W` lie below `W p` up to `spill`. Fill them up toward `W p` until the total is `W`. -/
theorem exists_cover {β : Type} {w spill : β → ℝ≥0∞} {W : ℝ≥0∞} (top : W ≠ ⊤) (p : PMF β) (le : ∀ x, w x ≤ W * p x + spill x)
    (sum : ∑' x, w x ≤ W) : ∃ p' : PMF β, (∀ x, w x ≤ W * p' x) ∧ W * excess p' p ≤ ∑' x, spill x := by
  by_cases zero : W = 0
  · exact ⟨p, fun x => ((ENNReal.le_tsum x).trans (sum.trans_eq zero)).trans zero_le, by simp [zero]⟩
  set D := ∑' x, (W * p x - w x)
  set a := W - ∑' x, w x
  have whole : ∑' x, W * p x = W := by rw [ENNReal.tsum_mul_left, p.tsum_coe, mul_one]
  have Dtop : D ≠ ⊤ := ne_top_of_le_ne_top top ((ENNReal.tsum_le_tsum fun x => tsub_le_self).trans_eq whole)
  have aD : a ≤ D := tsub_le_iff_left.2 (whole.symm.trans_le ((ENNReal.tsum_le_tsum fun x => le_add_tsub).trans_eq ENNReal.tsum_add))
  have fill : a / D * D = a := by
    by_cases d : D = 0
    · rw [d, mul_zero, le_antisymm (aD.trans_eq d) zero_le]
    · exact ENNReal.div_mul_cancel d Dtop
  have part : a / D ≤ 1 := ENNReal.div_le_of_le_mul (by rwa [one_mul])
  let b x := w x + a / D * (W * p x - w x)
  have total : ∑' x, b x = W := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, fill, add_tsub_cancel_of_le sum]
  have back (x) : W * PMF.normalize b (total ▸ zero) (total ▸ top) x = b x := by
    rw [PMF.normalize_apply, total, mul_comm, mul_assoc, ENNReal.inv_mul_cancel zero top, mul_one]
  refine ⟨.normalize b (total ▸ zero) (total ▸ top), fun x => (back x).symm ▸ le_self_add, ?_⟩
  rw [excess, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [ENNReal.mul_sub fun _ _ => top, back, tsub_le_iff_left]
  refine (add_le_add_right (mul_le_of_le_one_left' part) _).trans ?_
  rw [add_tsub_eq_max]
  exact max_le (le x) le_self_add

variable {ρ : Row} {R : Rotation}
/-- The heavy draw occurs with the chance `1 - 1/Z`. -/
theorem excess_tilted {Z : ℝ} (hZ : 1 ≤ Z) (h : ℕ) (p p' : PMF ((Party ρ → Twist R) × ℤ)) :
    .ofReal Z * excess (tilted Z h p) (tilted Z h p') ≤ .ofReal (Z - 1) * excess p p' := by
  have h0 : 0 < Z := one_pos.trans_le hZ
  have h1 : (1 / Z).toNNReal ≤ 1 := Real.toNNReal_le_one.2 ((div_le_one h0).2 hZ)
  have h2 : ENNReal.ofReal Z * (1 / Z).toNNReal = 1 := by
    rw [show ((1 / Z).toNNReal : ℝ≥0∞) = .ofReal (1 / Z) from rfl, ← ENNReal.ofReal_mul h0.le, mul_one_div_cancel h0.ne',
      ENNReal.ofReal_one]
  refine (mul_le_mul_right (excess_bind_right _ _ _) _).trans_eq ?_
  rw [mean, tsum_bool, PMF.bernoulli_apply, PMF.bernoulli_apply]
  simp only [min_eq_left h1, cond_true, cond_false, if_true, Bool.false_eq_true, if_false, excess_self, mul_zero, add_zero]
  rw [← mul_assoc, ENNReal.coe_sub, ENNReal.mul_sub fun _ _ => ENNReal.ofReal_ne_top, h2, ENNReal.coe_one, mul_one,
    ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]
/-- **One attempt.** If `Z - 1` times the masses of `heavy` cover the weights up to a remainder of total `s`, then some draw covers them, and the
simulator's draws lie within `s / Z`. -/
theorem near_one {Z s : ℝ} (hZ : 1 ≤ Z) (hs : 0 ≤ s) (C : Finset (Party ρ)) (e : Party ρ → Option Entry) (c : Chal) (h : ℕ)
    (heavy : PMF ((Party ρ → Twist R) × ℤ)) {spill : (Party ρ → Twist R) × ℤ → ℝ≥0∞}
    (le : ∀ x, weight C e c h x ≤ .ofReal (Z - 1) * heavy x + spill x) (small : ∑' x, spill x ≤ .ofReal s)
    (sum : ∑' x, weight (R := R) C e c h x ≤ .ofReal (Z - 1)) :
    ∃ heavy' : PMF ((Party ρ → Twist R) × ℤ), (∀ x, weight C e c h x ≤ .ofReal (Z - 1) * heavy' x) ∧
      statDist (tilted Z h heavy') (tilted Z h heavy) ≤ s / Z := by
  obtain ⟨p, cover, near⟩ := exists_cover ENNReal.ofReal_ne_top heavy le sum
  have h0 : 0 < Z := one_pos.trans_le hZ
  refine ⟨p, cover, (statDist_le_iff (by positivity)).2 ?_⟩
  rw [ENNReal.ofReal_div_of_pos h0, ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 h0).ne') (.inl ENNReal.ofReal_ne_top), mul_comm]
  exact (excess_tilted hZ h _ _).trans (near.trans small)
/-- **All attempts.** A sampler that covers the weights up to a remainder of total `s` in each case has a covering sampler beside it, and the
simulator's draws lie within `s` at all arguments. -/
theorem near_all {Z tail fail long s : ℝ} (chances : Chances ρ R Z tail fail long) (hs : 0 ≤ s)
    (heavy : Finset (Party ρ) → (Party ρ → Option Entry) → Chal → ℕ → PMF ((Party ρ → Twist R) × ℤ))
    (le : ∀ C h e c, ρ.fewest ≤ h → h ≤ ρ.m → h + #C = ρ.T' → Fit c → ∃ spill : (Party ρ → Twist R) × ℤ → ℝ≥0∞,
      ∑' x, spill x ≤ .ofReal s ∧ ∀ x, weight C e c h x ≤ .ofReal (Z - 1) * heavy C e c h x + spill x) :
    ∃ heavy', Covers Z heavy' ∧ ∀ C e c h, statDist (tilted Z h (heavy' C e c h)) (tilted Z h (heavy C e c h)) ≤ s := by
  have one (C e c h) : ∃ p : PMF ((Party ρ → Twist R) × ℤ),
      (ρ.fewest ≤ h → h ≤ ρ.m → h + #C = ρ.T' → Fit c → ∀ x, weight C e c h x ≤ .ofReal (Z - 1) * p x) ∧
      statDist (tilted Z h p) (tilted Z h (heavy C e c h)) ≤ s := by
    by_cases y : ρ.fewest ≤ h ∧ h ≤ ρ.m ∧ h + #C = ρ.T' ∧ Fit c
    · obtain ⟨a, b, d, f⟩ := y
      obtain ⟨spill, small, l⟩ := le C h e c a b d f
      obtain ⟨p, cover, near⟩ := near_one chances.ranges.1 hs C e c h _ l small (chances.lack C h e c a b d f)
      exact ⟨p, fun _ _ _ _ => cover, near.trans (div_le_self hs chances.ranges.1)⟩
    · exact ⟨_, fun a b d f => (y ⟨a, b, d, f⟩).elim, (statDist_self _).trans_le hs⟩
  choose heavy' cover near using one
  exact ⟨heavy', fun C h e c => cover C e c h, near⟩
end Glaze.Game.Near
