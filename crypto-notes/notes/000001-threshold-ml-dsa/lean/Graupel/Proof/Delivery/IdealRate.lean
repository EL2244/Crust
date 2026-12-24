import Graupel.Proof.Delivery.IdealAccept
import Graupel.Proof.Lem.Rejection
import Graupel.Proof.Top.LiveRate
open Common.Hop Graupel.Rejection
/-! # Graupel: the chance of acceptance at one block and one attempt

The bound on the rejection test by the count of blocks and attempts has a factor within 0.001 of 1 at one block and one
attempt. The simulated test accepts with chance at least 0.455 up to the rounding of Γ, so the real test on uniform
residues accepts with chance at least 0.453. -/
noncomputable section
namespace Graupel.Live
open Classical Finset Real Mldsa.LawG.VG Common Graupel.Proof.Hops.Core
open Graupel.Proof.Games
open Graupel.Proof Graupel.Proof.Sign Graupel.Proof.Plan.Wit Graupel.Proof.Head Graupel.Proof.Head.Win
variable {c : Challenge} {k : Fin 7}
/-- One block and one attempt: the test rejects with chance at most 0.547. -/
theorem rate_one (E : Engine) {s γ} (hs : s ∈ testedKey.support) (hγ : γ ∈ (roundedGamma (gammaCentre s)).support) (hc : GoodChallenge c) :
    avg (Plan.engine lowBand bandDamping E).dist (fun b => indB (!(rejectionTest b k c s γ).2 (rangeOf (rejectionTest b k c s γ).1))) ≤
      .ofReal 0.547 := by
  have key := Plan.bridgeCount ⟨1, 1, 0⟩ E certified hs hγ fun _ => rejects c k
  rw [chance_rejects one_pos one_pos hc, chance_rejects one_pos one_pos hc] at key
  have box : Gamma.Box ((Plan.engine lowBand bandDamping E).rounding s γ) := fun i =>
    (Plan.cut_meets (Plan.each_meets hγ i)).trans (by norm_num)
  have mock (b) : avg ((Plan.engine lowBand bandDamping E).mock ((Plan.engine lowBand bandDamping E).rounding s γ) b k c (7884, 1314) 0)
      (fun v => indB (Witness.bit (some v) == some false)) ≤ .ofReal 0.5451 := by
    rw [Engine.mock, avg_bind', Engine.flag, avg_bind']
    refine (avg_mono fun l => ?_).trans (Hops.Core.avg_const ..).le
    simp only [Hops.Core.avg_map, avg_rejected]
    have near := abs_le.1 (Gamma.tilt_near hc box)
    have g : 0.455 ≤ (Plan.engine lowBand bandDamping E).g l := weight_low l
    have g' := (Gamma.capped E _ lowBand bandDamping _ certified l).2
    generalize (Plan.engine lowBand bandDamping E).g l = x at g g'
    generalize exp (-Rejection.slope * ∑ i, autocorrelation c i * (Plan.engine lowBand bandDamping E).rounding s γ i) = y at near
    rw [avg, tsum_bool, coin_false (by nlinarith) (by nlinarith)]
    simp only [Bool.not_false, Bool.not_true, indB, if_true, Bool.false_eq_true, if_false, mul_one, mul_zero, add_zero]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have small := ENNReal.toReal_le_of_le_ofReal (by norm_num) ((avg_mono (p := (Plan.engine lowBand bandDamping E).dist) mock).trans
    (Hops.Core.avg_const ..).le)
  have a : (((Gate.s0 : ℚ) : ℝ) ^ min 1 1 * ((Gate.sig : ℚ) : ℝ) ^ 1) ^ (1 / 450 : ℝ) ≤ 1.001 := by
    rw [Lem.Rejection.blockFactor_eq, Lem.Rejection.attemptFactor_eq, min_self, pow_one, pow_one]
    have one : 1 ≤ Rejection.blockFactor * Rejection.attemptFactor := by
      norm_num [Rejection.blockFactor, Rejection.attemptFactor]
    refine (rpow_le_rpow_of_exponent_le one (show (1 / 450 : ℝ) ≤ 1 by norm_num)).trans ?_
    rw [rpow_one]; norm_num [Rejection.blockFactor, Rejection.attemptFactor]
  have b : (0.5451 : ℝ) ^ (1 - 1 / 450 : ℝ) ≤ 0.5451 * 1.002 := by
    have u : (1.002 : ℝ)⁻¹ ≤ 0.5451 ^ (((450 : ℕ) : ℝ)⁻¹) := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 0.002 by norm_num) 450
      refine (pow_rpow_inv_natCast (n := 450) (by norm_num) (by norm_num)).ge.trans (rpow_le_rpow (by positivity) ?_ (by positivity))
      rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
      exact le_trans (by norm_num) (this.trans_eq (by norm_num only))
    rw [rpow_sub (by norm_num), rpow_one, one_div, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left u (show (0 : ℝ) ≤ 0.5451 * 1.002 by norm_num)
    push_cast at this
    exact le_trans (by norm_num) this
  have d : ((min 1 1 : ℕ) : ℝ) * ((Gate.eps : ℚ) : ℝ) ≤ 0.0001 := by
    rw [Lem.Rejection.blockTerm_eq]; norm_num [Rejection.blockTerm]
  have := key.trans (add_le_add (mul_le_mul a ((rpow_le_rpow ENNReal.toReal_nonneg small (by norm_num)).trans b)
    (rpow_nonneg ENNReal.toReal_nonneg _) (by norm_num)) d)
  simp only [Engine.shot, avg_rejected] at this
  refine (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_mono fun _ => ?_).trans (Hops.Core.avg_const ..).le))
    (by norm_num)).2 (this.trans (by norm_num))
  unfold indB; split_ifs <;> simp
end Graupel.Live

namespace Graupel.Luck.Ideal
open Classical Common Graupel.Live
open scoped ENNReal
/-- For each key that the dealer can draw, its Γ and each good challenge, the test accepts on uniform residues with chance
at least a. -/
def AcceptsAt (a : ℝ) : Prop := ∀ s ∈ testedKey.support, ∀ Γ ∈ (roundedGamma (gammaCentre s)).support, ∀ k c,
  GoodChallenge c → ENNReal.ofReal a ≤ (unif Residues).map (accepts s Γ k c) true
theorem acceptsAt : AcceptsAt 0.453 := fun s hs Γ hΓ k c hc => by
  have h : (unif Residues).map (accepts s Γ k c) false ≤ .ofReal 0.547 := by
    refine le_trans (le_of_eq ?_) (rate_one (k := k) engine.toEngine hs hΓ hc)
    rw [Proof.Sign.Engine.dist, Proof.Hops.Core.avg_map]
    exact map_false ..
  have e := map_true_add_false (unif Residues) (accepts s Γ k c)
  have one : (1 : ℝ≥0∞) = .ofReal 0.453 + .ofReal 0.547 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [one] at e
  calc ENNReal.ofReal 0.453 = .ofReal 0.453 + .ofReal 0.547 - .ofReal 0.547 := (ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top).symm
    _ ≤ .ofReal 0.453 + .ofReal 0.547 - (unif Residues).map (accepts s Γ k c) false := tsub_le_tsub_left h _
    _ = _ := by rw [← e, ENNReal.add_sub_cancel_right (PMF.apply_ne_top _ _)]
end Graupel.Luck.Ideal
