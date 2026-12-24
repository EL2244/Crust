import Graupel.Proof.GammaMain
import Graupel.Proof.Gauss.Core.Base
import Graupel.Proof.Top.LiveWeight
import Graupel.Statement.Liveness
open Common.Hop Graupel.Rejection Graupel.Witness
/-! # Graupel: the rejection test accepts often -/
noncomputable section
namespace Graupel.Live
open Classical Finset Real Mldsa.LawG.VG Common Graupel.Proof.Hops.Core
open Graupel.Proof.Games
open Graupel.Proof Graupel.Proof.Sign Graupel.Proof.Plan.Wit Graupel.Proof.Head Graupel.Proof.Head.Win

/-- One block and one use at position k. The verdict is whether the use was rejected. -/
def rejects (c : Challenge) (k : Fin 7) : Prog Rejection.Call Rejection.Call.Reply Bool :=
  .ask (.inl 0) fun _ => .ask (.inr (request c k)) fun r => .ret (bit r == some false)
variable {C : Caps} {E : Engine} {c : Challenge} {k : Fin 7}
theorem chance_rejects {shot : E.Shot} (hb : 0 < C.blocks) (ht : 0 < C.tries) (hc : GoodChallenge c) :
    (completes C E shot).chance (fun _ => rejects c k) = (avg E.dist fun b =>
      avg (shot b k c (7884, 1314) 0) fun v => indB (bit (some v) == some false)).toReal := by
  obtain ⟨x, -, e, hx⟩ := Run.chance_eq C E shot fun _ => rejects c k
  rw [e, hx, rejects, worth_new hb]
  refine congrArg _ ((avg_bind' ..).trans (congrArg _ (funext fun b => (avg_bind' ..).trans ((avg_pure ..).trans
    ((avg_pure ..).trans ?_)))))
  exact (worth_use hc b k List.not_mem_nil ht _).trans (congrArg _ (funext fun v => worth_ret ..))
theorem avg_rejected (l a dev μ) : avg (outcome l a dev μ) (fun v => indB (bit (some v) == some false)) = indB (!a) :=
  (Signer.Bridge.avg_congr_on fun v h => by rw [bit_shown h]; cases a <;> rfl).trans (Hops.Core.avg_const ..)
theorem rate (E : Engine) {s γ} (hs : s ∈ testedKey.support) (hγ : γ ∈ (roundedGamma (gammaCentre s)).support) (hc : GoodChallenge c) :
    avg (Plan.engine lowBand bandDamping E).dist (fun b => indB (!(rejectionTest b k c s γ).2 (rangeOf (rejectionTest b k c s γ).1))) ≤
      .ofReal 0.6 := by
  have key := Plan.bridge ⟨1, 1, 0⟩ E _ lowBand bandDamping _ (by decide) certified s hs γ hγ fun _ => rejects c k
  rw [chance_rejects one_pos one_pos hc, chance_rejects one_pos one_pos hc] at key
  have box : Gamma.Box ((Plan.engine lowBand bandDamping E).rounding s γ) := fun i =>
    (Plan.cut_meets (Plan.each_meets hγ i)).trans (by norm_num)
  have mock (b) : avg ((Plan.engine lowBand bandDamping E).mock ((Plan.engine lowBand bandDamping E).rounding s γ) b k c (7884, 1314) 0)
      (fun v => indB (bit (some v) == some false)) ≤ .ofReal 0.546 := by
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
  have a : (2 : ℝ) ^ (0.115 : ℝ) ≤ 1.091 := (rpow_le_rpow_of_exponent_le one_le_two (show (0.115 : ℝ) ≤ ((8 : ℕ) : ℝ)⁻¹ by norm_num)).trans
    ((rpow_le_rpow (by norm_num) (show (2 : ℝ) ≤ 1.091 ^ 8 by norm_num) (by norm_num)).trans_eq
      (pow_rpow_inv_natCast (by norm_num) (by norm_num)))
  have b : (0.546 : ℝ) ^ (1 - 1 / 450 : ℝ) ≤ 0.546 * 1.002 := by
    have u : (1.002 : ℝ)⁻¹ ≤ 0.546 ^ (((450 : ℕ) : ℝ)⁻¹) := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 0.002 by norm_num) 450
      refine (pow_rpow_inv_natCast (n := 450) (by norm_num) (by norm_num)).ge.trans (rpow_le_rpow (by positivity) ?_ (by positivity))
      rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
      exact le_trans (by norm_num) (this.trans_eq (by norm_num only))
    rw [rpow_sub (by norm_num), rpow_one, one_div, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left u (show (0 : ℝ) ≤ 0.546 * 1.002 by norm_num)
    push_cast at this
    exact le_trans (by norm_num) this
  have d : (2 : ℝ) ^ (-136.7 : ℝ) ≤ 2 ^ (-10 : ℤ) := by
    rw [← rpow_intCast]; exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have := key.trans (add_le_add (mul_le_mul a ((rpow_le_rpow ENNReal.toReal_nonneg small (by norm_num)).trans b)
    (rpow_nonneg ENNReal.toReal_nonneg _) (by norm_num)) d)
  simp only [Engine.shot, avg_rejected] at this
  refine (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_mono fun _ => ?_).trans (Hops.Core.avg_const ..).le))
    (by norm_num)).2 (this.trans (by norm_num))
  unfold indB; split_ifs <;> simp
theorem map_false {α : Type} (p : PMF α) (f : α → Bool) : p.map f false = avg p fun a => indB (!f a) := by
  rw [PMF.map_apply, avg]
  exact tsum_congr fun a => by cases f a <;> simp [indB]
theorem acceptRate : AcceptRate := fun s hs Γ hΓ c k hc => by
  refine le_trans (le_of_eq ?_) (rate (k := k) engine.toEngine hs hΓ hc)
  rw [Engine.dist, Hops.Core.avg_map]
  exact map_false ..
end Graupel.Live
