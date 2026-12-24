import Graupel.Proof.Delivery.IdealRate
import Graupel.Proof.Delivery.Uniform
import Graupel.Witness.Builds.Value.Often
open Common.Hop Graupel.Rejection
/-! # Graupel: how often a fresh challenge is good and meets a given verdict of the rejection test -/
noncomputable section
namespace Graupel.Live
open Classical Finset Real Mldsa.LawG.VG Common Graupel.Proof.Hops.Core
open Graupel.Proof.Games
open Graupel.Proof Graupel.Proof.Sign Graupel.Proof.Plan.Wit Graupel.Proof.Head Graupel.Proof.Head.Win Graupel.Witness
variable {c : Challenge} {k : Fin 7}
/-- One block and one use at position k. The verdict is whether the use was accepted. -/
def takes (c : Challenge) (k : Fin 7) : Prog Rejection.Call Rejection.Call.Reply Bool :=
  .ask (.inl 0) fun _ => .ask (.inr (request c k)) fun r => .ret (bit r == some true)
theorem chance_takes {C : Caps} {E : Engine} {shot : E.Shot} (hb : 0 < C.blocks) (ht : 0 < C.tries) (hc : GoodChallenge c) :
    (completes C E shot).chance (fun _ => takes c k) = (avg E.dist fun b =>
      avg (shot b k c (7884, 1314) 0) fun v => indB (bit (some v) == some true)).toReal := by
  obtain ⟨x, -, e, hx⟩ := Run.chance_eq C E shot fun _ => takes c k
  rw [e, hx, takes, worth_new hb]
  refine congrArg _ ((avg_bind' ..).trans (congrArg _ (funext fun b => (avg_bind' ..).trans ((avg_pure ..).trans
    ((avg_pure ..).trans ?_)))))
  exact (worth_use hc b k List.not_mem_nil ht _).trans (congrArg _ (funext fun v => worth_ret ..))
theorem avg_taken (l a dev μ) : avg (outcome l a dev μ) (fun v => indB (bit (some v) == some true)) = indB a :=
  (Signer.Bridge.avg_congr_on fun v h => by rw [bit_shown h]; cases a <;> rfl).trans (Hops.Core.avg_const ..)
/-- One block and one attempt: the test accepts with chance at most 0.57. -/
theorem rate_most (E : Engine) {s γ} (hs : s ∈ testedKey.support) (hγ : γ ∈ (roundedGamma (gammaCentre s)).support) (hc : GoodChallenge c) :
    avg (Plan.engine lowBand bandDamping E).dist (fun b => indB ((rejectionTest b k c s γ).2 (rangeOf (rejectionTest b k c s γ).1))) ≤
      .ofReal 0.57 := by
  have key := Plan.bridgeCount ⟨1, 1, 0⟩ E certified hs hγ fun _ => takes c k
  rw [chance_takes one_pos one_pos hc, chance_takes one_pos one_pos hc] at key
  have box : Gamma.Box ((Plan.engine lowBand bandDamping E).rounding s γ) := fun i =>
    (Plan.cut_meets (Plan.each_meets hγ i)).trans (by norm_num)
  have mock (b) : avg ((Plan.engine lowBand bandDamping E).mock ((Plan.engine lowBand bandDamping E).rounding s γ) b k c (7884, 1314) 0)
      (fun v => indB (bit (some v) == some true)) ≤ .ofReal 0.5676 := by
    rw [Engine.mock, avg_bind', Engine.flag, avg_bind']
    refine (avg_mono fun l => ?_).trans (Hops.Core.avg_const ..).le
    simp only [Hops.Core.avg_map, avg_taken]
    have near := abs_le.1 (Gamma.tilt_near hc box)
    have g := Gamma.capped E _ lowBand bandDamping _ certified l
    generalize (Plan.engine lowBand bandDamping E).g l = x at g
    generalize exp (-Rejection.slope * ∑ i, autocorrelation c i * (Plan.engine lowBand bandDamping E).rounding s γ i) = y at near
    rw [avg, tsum_bool]
    simp only [indB, if_true, Bool.false_eq_true, if_false, mul_one, mul_zero, zero_add]
    exact (min_le_left ..).trans (ENNReal.ofReal_le_ofReal (by nlinarith [g.1, g.2]))
  have small := ENNReal.toReal_le_of_le_ofReal (by norm_num) ((avg_mono (p := (Plan.engine lowBand bandDamping E).dist) mock).trans
    (Hops.Core.avg_const ..).le)
  have a : (((Gate.s0 : ℚ) : ℝ) ^ min 1 1 * ((Gate.sig : ℚ) : ℝ) ^ 1) ^ (1 / 450 : ℝ) ≤ 1.001 := by
    rw [Lem.Rejection.blockFactor_eq, Lem.Rejection.attemptFactor_eq, min_self, pow_one, pow_one]
    have one : 1 ≤ Rejection.blockFactor * Rejection.attemptFactor := by
      norm_num [Rejection.blockFactor, Rejection.attemptFactor]
    refine (rpow_le_rpow_of_exponent_le one (show (1 / 450 : ℝ) ≤ 1 by norm_num)).trans ?_
    rw [rpow_one]; norm_num [Rejection.blockFactor, Rejection.attemptFactor]
  have b : (0.5676 : ℝ) ^ (1 - 1 / 450 : ℝ) ≤ 0.5676 * 1.002 := by
    have u : (1.002 : ℝ)⁻¹ ≤ 0.5676 ^ (((450 : ℕ) : ℝ)⁻¹) := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 0.002 by norm_num) 450
      refine (pow_rpow_inv_natCast (n := 450) (by norm_num) (by norm_num)).ge.trans (rpow_le_rpow (by positivity) ?_ (by positivity))
      rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
      exact le_trans (by norm_num) (this.trans_eq (by norm_num only))
    rw [rpow_sub (by norm_num), rpow_one, one_div, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left u (show (0 : ℝ) ≤ 0.5676 * 1.002 by norm_num)
    push_cast at this
    exact le_trans (by norm_num) this
  have d : ((min 1 1 : ℕ) : ℝ) * ((Gate.eps : ℚ) : ℝ) ≤ 0.0001 := by
    rw [Lem.Rejection.blockTerm_eq]; norm_num [Rejection.blockTerm]
  have := key.trans (add_le_add (mul_le_mul a ((rpow_le_rpow ENNReal.toReal_nonneg small (by norm_num)).trans b)
    (rpow_nonneg ENNReal.toReal_nonneg _) (by norm_num)) d)
  simp only [Engine.shot, avg_taken] at this
  refine (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_mono fun _ => ?_).trans (Hops.Core.avg_const ..).le))
    (by norm_num)).2 (this.trans (by norm_num))
  unfold indB; split_ifs <;> simp
end Graupel.Live

namespace Graupel.Control
open Classical Finset Function Common Graupel.Live Graupel.Luck Graupel.Luck.Tie Graupel.Luck.Ideal
open scoped ENNReal BigOperators
set_option exponentiation.threshold 7000
set_option synthInstance.maxSize 1024
/-- The lower bounds on the chances to reject and to accept. -/
def rateOf (b : Bool) : ℝ := if b then 0.453 else 0.43
theorem verdict_low {s Γ c} (hs : s ∈ testedKey.support) (hΓ : Γ ∈ (roundedGamma (gammaCentre s)).support) (hc : GoodChallenge c)
    (k b) : ENNReal.ofReal (rateOf b) ≤ avg (unif Residues) fun φ => if accepts s Γ k c φ = b then 1 else 0 := by
  have eq : avg (unif Residues) (fun φ => if accepts s Γ k c φ = b then 1 else 0) = (unif Residues).map (accepts s Γ k c) b := by
    rw [PMF.map_apply, avg]
    exact tsum_congr fun φ => by by_cases e : accepts s Γ k c φ = b <;> simp [e, eq_comm (a := b)]
  rw [eq]
  cases b
  swap; · exact acceptsAt s hs Γ hΓ k c hc
  have h : (unif Residues).map (accepts s Γ k c) true ≤ .ofReal 0.57 := by
    refine le_trans (le_of_eq ?_) (rate_most (k := k) engine.toEngine hs hΓ hc)
    rw [Proof.Sign.Engine.dist, Proof.Hops.Core.avg_map]
    exact Hop.map_true ..
  refine ENNReal.le_of_add_le_add_left (a := .ofReal 0.57) ENNReal.ofReal_ne_top ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num [rateOf]), show (0.57 + rateOf false : ℝ) = 1 by norm_num [rateOf],
    ENNReal.ofReal_one, ← map_true_add_false (unif Residues) (accepts s Γ k c)]
  exact add_le_add_left h _
/-- The first good challenge among 16 has the verdict b on the block. -/
def Meets (s : Pair) (Γ : Gamma) (k : Fin 7) (b : Bool) (φ : Residues) (c : Fin 16 → Challenge) : Prop :=
  ∃ j ∈ firstGood c, accepts s Γ k (c j) φ = b
def meets (s : Pair) (Γ : Gamma) (k : Fin 7) (b : Bool) (φ : Residues) : ℝ≥0∞ :=
  avg (each 16 fun _ => (unif Out).map sampleInBall) fun c => if Meets s Γ k b φ c then 1 else 0
theorem meets_le (s Γ k b φ) : meets s Γ k b φ ≤ 1 := avg_le_one' _ fun _ => by split_ifs <;> simp
theorem meets_uniform {s Γ} (hs : s ∈ testedKey.support) (hΓ : Γ ∈ (roundedGamma (gammaCentre s)).support) (k b) :
    .ofReal (rateOf b) * Builds.Value.found ≤ avg (unif Residues) (meets s Γ k b) := by
  unfold meets Builds.Value.found
  rw [avg_comm', avg, avg, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun c => ?_
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  cases e : firstGood c with
  | none => simp
  | some j =>
    simp only [Option.isSome_some, if_true, mul_one, Meets, e, Option.mem_def, Option.some.injEq, exists_eq_left']
    exact verdict_low hs hΓ (firstGood_good e) k b
/-- For a uniform seed, the residues of one block are nearly uniform. -/
theorem residues_near {f : Residues → ℝ≥0∞} (le : ∀ φ, f φ ≤ 1) : avg (unif Residues) f ≤
    avg (unif GeneratorSeed) (fun K => avg (unif Streams) fun α => f (residues K α)) + .ofReal (2 ^ (-3100 : ℝ)) := by
  have key := Uniform.product_near (A := Streams) residues Uniform.Tied (fun κ free => Uniform.expect_onto_pair (Uniform.both κ)
    (Uniform.both_onto free)) (P := fun _ => 1) (fun _ => by simp) (f := fun φ => (f φ).toReal) (fun _ => ENNReal.toReal_nonneg)
    fun _ => Uniform.real_le (le _)
  have near := abs_le_of_sq_le_sq ((key.trans Uniform.tied_le).trans Uniform.figure) (by positivity)
  refine Uniform.le_add_of_abs (avg_le_one' _ le) (avg_le_one' _ fun _ => avg_le_one' _ fun _ => le _) ?_
  simp only [one_mul, Fintype.expect_const] at near
  refine le_trans (le_of_eq ?_) (neg_le_of_abs_le near |> neg_le.1)
  rw [neg_sub]
  exact congrArg₂ (· - ·) (Uniform.toReal_avg fun _ => Uniform.fin (le _)) ((Uniform.toReal_avg fun K =>
    Uniform.fin (avg_le_one' _ fun _ => le _)).trans (expect_congr rfl fun K _ => Uniform.toReal_avg fun _ => Uniform.fin (le _)))
/-- On the dealer's keys and uniform streams. -/
theorem meets_dealt (k b) : .ofReal (rateOf b) * Builds.Value.found ≤ avg keyGenDist (fun κ => avg (unif Streams) fun α =>
    meets κ.s κ.Γ k b (residues (seedOf κ.sk) α)) + (.ofReal (2 ^ (-1480 : ℝ)) + .ofReal (2 ^ (-3100 : ℝ))) := by
  rw [avg_keys fun _ s Γ sk => avg (unif Streams) fun α => meets s Γ k b (residues (seedOf sk) α), avg_const']
  refine (avg_const' testedKey _).ge.trans (avg_le_add fun s hs => (avg_const' (roundedGamma (gammaCentre s)) _).ge.trans
    (avg_le_add fun Γ hΓ => (meets_uniform hs hΓ k b).trans ((residues_near (meets_le s Γ k b)).trans ?_)))
  rw [← add_assoc]
  exact add_le_add_left (seed_near (φ := fun K => avg (unif Streams) fun α => meets s Γ k b (residues K α))
    fun _ => avg_le_one' _ fun _ => meets_le ..) _
end Graupel.Control
