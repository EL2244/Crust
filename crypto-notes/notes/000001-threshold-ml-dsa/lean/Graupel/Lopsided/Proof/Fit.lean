import Graupel.Lopsided.Proof.Abstract
import Graupel.Lopsided.Proof.Rate
import Graupel.Proof.Fit.Join
/-! # The real test at the lopsided key's constants meets the tolerances, and the bound passes to the game on attempts -/
noncomputable section
namespace Graupel.Lopsided
open Classical Finset Function Common Matrix Graupel.Rejection Graupel.Rejection.Abstract Graupel.Rejection.Fit
open Graupel.Proof Mldsa.LawG Mldsa.LawG.Lb Mldsa.LawG.VG
open Graupel.Proof.Plan hiding real use hit hit_nonneg mean_hit energy_le shift_le acc_eq window_eq Windows Labels weights mixes
  nonces
open Graupel.Proof.Run (scaled)
open Graupel.Lem.Rejection (certified bare attempts_eq)
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000

theorem bounds_eq (c : ℝ) : bounds c 0 = 24 / 10 ^ 17 ∧ bounds c 1 = 2247 / 10 ^ 15 ∧ bounds c 2 = 61174670 / 10 ^ 12 ∧
    bounds c 7 = c := by
  simp only [bounds, Cof]; norm_num [consts]

/-! ## The simulated value -/
theorem density_near (l : Fin P4) : (1 - 1 / 2 ^ 35) / P4 ≤ bandDensity signingPlan lowBand bandDamping l ∧
    bandDensity signingPlan lowBand bandDamping l ≤ (1 + 1 / 2 ^ 35) / P4 := by
  have t : (0 : ℝ) < P4 := by norm_num [P4]
  obtain ⟨a, b⟩ := abs_le.1 (Label.damped l)
  rw [Label.share]
  exact ⟨div_le_div_of_nonneg_right (by linarith) t.le, div_le_div_of_nonneg_right (by linarith) t.le⟩
theorem density_pos (l : Fin P4) : 0 < bandDensity signingPlan lowBand bandDamping l :=
  lt_of_lt_of_le (by norm_num [P4]) (density_near l).1
theorem band_sum : ∑ l : Fin P4, lowBand.eval P4 bandDamping l = 0 := by
  simpa using VglabelP.sum_eval_shift P4 plan_ok.t_pos lowBand bandDamping Label.labels.apart 0
theorem value_apply (v : Fin P4) : valueDistribution v = .ofReal (bandDensity signingPlan lowBand bandDamping v) := by
  have e (l : Fin P4) : bandDensity Rejection.signingPlan lowBand bandDamping l =
      bandDensity signingPlan lowBand bandDamping l := by unfold bandDensity; rfl
  rw [valueDistribution, labels_apply lowBand bandDamping ?_ v, e]
  rw [sum_congr rfl fun l _ => congrArg ENNReal.ofReal ((e l).trans (Label.share l)),
    ← ENNReal.ofReal_sum_of_nonneg fun l _ => Label.share l ▸ (density_pos l).le, ← sum_div, sum_add_distrib, band_sum, add_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    div_self (by norm_num [P4]), ENNReal.ofReal_one]
theorem value_eq (v : Fin P4) : (valueDistribution v).toReal = bandDensity signingPlan lowBand bandDamping v := by
  rw [value_apply, ENNReal.toReal_ofReal (density_pos v).le]

/-! ## The shift and the chances -/
def lam (μ : Mask.Mk) : Fin (2 ^ signingPlan.maskBits) := Plan.lam μ
theorem lam_val (μ : Mask.Mk) : (lam μ).val = indexOf μ := Plan.lam_val μ
def maskLaw (k : Fin 7) (ε : Co → Bool) (l : Fin (2 ^ signingPlan.maskBits)) : ℝ := Plan.maskLaw k ε l
theorem sum_maskLaw (k ε) (f : Fin (2 ^ signingPlan.maskBits) → ℝ) :
    ∑ l, maskLaw k ε l * f l = ∑ μ, Mask.κ (1 / 769 ^ 3) k ε μ * f (lam μ) := Plan.sum_maskLaw k ε f
theorem energy_le {c : Challenge} (hc : GoodChallenge c) {s : Pair} (hs : KeyTest s) : (energy c s : ℝ) ≤ 4042 ^ 2 := by
  have hf : sideSum (polyMul c (polyConj c) · ^ 2) ≤ 1250 := hc.2.1
  rw [energy_eq hc]
  unfold KeyTest at hs
  generalize polyMul c (polyConj c) = a at hf ⊢
  generalize correlation 1 36 s s = g at hs ⊢
  have cs := Real.sum_mul_le_sqrt_mul_sqrt (univ.filter fun k : Fin 256 => 1 ≤ k.val ∧ k.val ≤ 127)
    (fun k => (a k : ℝ)) fun k => (g k : ℝ)
  unfold sideSum at hf hs ⊢
  have sa : ∑ k : Fin 256 with 1 ≤ k.val ∧ k.val ≤ 127, (a k : ℝ) ^ 2 ≤ 1250 := by exact_mod_cast hf
  have side := cs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt sa) (Real.sqrt_nonneg _))
  rw [← Real.sqrt_mul (by norm_num)] at side
  push_cast at hs ⊢; linarith
def hit (b : Bool) (l : Fin P4) (z : ℤ) (m : Mask.Mk × Fin P4) : ℝ :=
  if signingPlan.accepts l (lam m.1) = b then (if l = modP4 (m.2.val + (z + signingPlan.maskOf (lam m.1) + signingPlan.offset)) then 1 else 0) else 0
theorem hit_nonneg (b l z m) : 0 ≤ hit b l z m := by unfold hit; split_ifs <;> norm_num
theorem mean_hit (b : Bool) (k ξ) (l : Fin P4) (z : ℤ) : ∑ m, Plan.extra k ξ m * hit b l z m =
    ∑ i, if signingPlan.accepts l i = b then maskLaw k ξ.1 i * noiseChance (signingPlan.arg l i - z) else 0 := by
  have e (i : Fin (2 ^ signingPlan.maskBits)) : noiseChance (signingPlan.arg l i - z) = noiseChance (l.val - (z + signingPlan.maskOf i + signingPlan.offset)) :=
    (VgwinP.per_emod headLaw_per _ z).trans (congrArg _ (by ring))
  simp only [← mul_ite_zero, e]
  rw [sum_maskLaw, Fintype.sum_prod_type]
  refine sum_congr rfl fun μ _ => ?_
  simp only [Plan.extra, mul_assoc, ← mul_sum, hit]
  split_ifs
  · rw [sum_heads]
  · simp
variable (s : Pair) (Γ : Gamma)
theorem hit_state {k c} (hc : GoodChallenge c) (ω : Draw) (b l) :
    hit b l (statistic s Γ k c (blockSource.x (hidden ω))) ((state ω).2 k) =
      if verdict s Γ k c (plain ω.1) = (l, b) then 1 else 0 := by
  have i : (lam ((state ω).2 k).1).val = maskBits (plain ω.1) k := (lam_val _).trans (masks ω k).symm
  have r : modP4 (((state ω).2 k).2.val + (logRatio (nonce (plain ω.1) k) c s Γ +
      signingPlan.maskOf (lam ((state ω).2 k).1) + signingPlan.offset)) = (rejectionTest (plain ω.1) k c s Γ).1 :=
    residue_eq.2 (by
      rw [show signingPlan.maskOf _ = mask _ from mask_eq _, i]
      exact (congrArg (fun x => (x + _) % _) (residue_cast _)).trans
        ((Int.emod_add_emod ..).trans (congrArg (· % _) (by
          rw [show signingPlan.offset = 2844651925 from rfl, show blockOf = plain from rfl]; push_cast; ring))))
  rw [statistic_hidden s Γ hc, hit, r, acc_eq, i, ← ite_and]
  exact if_congr ⟨fun h => Prod.ext h.2.symm (h.2 ▸ h.1), fun h => by cases h; exact ⟨rfl, rfl⟩⟩ rfl rfl
theorem hit_boole (b l z m) : hit b l z m = if hit b l z m = 1 then 1 else 0 := by
  rw [hit, ← ite_and]; exact if_congr (boole_eq_one _).symm rfl rfl
theorem given_verdict {k c} (hc : GoodChallenge c) (ξ b l) : chanceGiven ξ (verdict s Γ k c · = (l, b)) =
    ∑ m, Plan.extra k (back ξ) m * hit b l (statistic s Γ k c (blockSource.x ξ)) m := by
  rw [given_one k (fun m => hit b l (statistic s Γ k c (blockSource.x ξ)) m = 1) fun ω e => by
    rw [← e, hit_state s Γ hc, boole_eq_one]]
  exact sum_congr rfl fun m _ => congrArg _ (by convert (hit_boole ..).symm)

/-- The data that the certificate reads. -/
def use : Use layout {c // Covered s Γ c} (Hidden Coordinate) signingPlan where
  v := (tests s Γ).v
  supp := (tests s Γ).supp
  Sint k c := statistic s Γ k c
  r _ c := gammaOffset s Γ c
  Pm k _ ξ := maskLaw k (back ξ).1
  P0 := bandDensity signingPlan lowBand bandDamping
theorem tests_eq : tests s Γ = (use s Γ).acts signingPlan noiseChance blockSource := by
  refine tests_ext (.trans (b := (use s Γ).v) rfl rfl) (funext₃ fun _ _ v => ?_) (funext₃ fun _ c v => ?_)
    (funext₃ fun k c v => funext fun ξ => ?_) (funext₃ fun k c v => funext fun ξ => ?_)
  · simp only [tests, use, Use.acts, value_eq]
  · simp only [tests, use, Use.acts, acceptRate]; ring
  · exact (given_verdict s Γ c.2.1 ξ true v).trans (mean_hit ..)
  · refine ((given_verdict s Γ c.2.1 ξ false v).trans (mean_hit ..)).trans ?_
    simp only [use, Use.acts, rejSum]
    exact sum_congr rfl fun i _ => by generalize signingPlan.accepts v i = a; cases a <;> rfl

theorem numbers (hs : KeyTest s) (top cap : ℝ) : GateNumV2 signingPlan noiseChance lowBand bandDamping (use s Γ) blockSource
    rho natUnits tiltFit shiftCap top cap (bounds scale) (3 / 2 ^ 36) where
  plan := plan_ok
  q_nonneg := headLaw_nonneg
  q_per := headLaw_per
  q_sum := headLaw_sum
  mask_sum k _ ξ := by
    have := sum_maskLaw k (back ξ).1 fun _ => 1
    simp only [mul_one] at this
    exact this.trans (Mask.κ_sum fixed0 fixed1 k (back ξ).1)
  mask k _ ξ l := (bounds_eq scale).1 ▸ maskLaw_near k (back ξ).1 l
  stat k c ξ := by
    obtain ⟨z, hz⟩ := whole (back ξ).1 (back ξ).2
    have e := stat_at s Γ (k := k) c.2.1 (y := blockSource.x ξ)
      (x := (fun i => z (slot k (.inl i)), fun i => z (slot k (.inr i)))) fun p => by
        rw [x_eq]; cases p <;> exact hz _
    exact (congrArg (fun x : ℝ => ((⌊x⌋ : ℤ) : ℝ)) e).trans ((congrArg _ (Int.floor_intCast _)).trans e.symm)
  eps_le := by
    rw [(bounds_eq scale).2.1, tiltFit, show (q * 197256 / P4 : ℝ) = step from rfl, step_eq]
    norm_num [natScale, natUnits, abs_le]
  r_le _ c := by rw [(bounds_eq _).2.2.1]; exact c.2.2.trans (by norm_num)
  v_le k c := by
    have := energy_le c.2.1 hs
    show normSq (placed k (challengeTimes c s)) ≤ _
    rw [← normSq_co, placed_shift, sq_shift (slots.1 k), step_eq, Plan.rho_sq]
    norm_num [shiftCap] at this ⊢; linarith
  winA := windows.window
  w0_lo := (bounds_eq scale).2.2.2.symm ▸ windows.least
  w0_hi := (bounds_eq scale).2.2.2.symm ▸ windows.most
  w1 := (bounds_eq scale).2.2.2.symm ▸ windows.kept
  wup := (bounds_eq scale).2.2.2.symm ▸ windows.above
  zlow := Label.labels.band
  zstar := Label.labels.damped
  zstar_sum := band_sum
  f_ne := Label.labels.apart
  zdec := Label.labels.sharp
  zres b2 r h0 h1 h2 := by
    have := Label.labels.rest b2 r h0 h1 h2
    simp only [bandAngle, Complex.ofReal_mul (2 * Real.pi * _ / _), Complex.ofReal_div, Complex.ofReal_mul 2,
      Complex.ofReal_mul (2 * Real.pi), Complex.ofReal_ofNat, Complex.ofReal_intCast, Complex.ofReal_natCast] at this
    exact this
  P0_eq _ := rfl
theorem checked : QOK (769 ^ 4) 29940457355 2771423214 85377888 natUnits shiftCap (6853 / 16000) (312569 / 500000)
    (9602 / 10000) (3 / 2 ^ 47) (7 / 2 ^ 40) (23 / 2 ^ 41) (1 / 2 ^ 33) (1 / 2 ^ 50) (55 / 2 ^ 47) consts 16 10 10 := by
  constructor <;> decide +kernel
theorem meets : Meets := fun s Γ hs => by
  have e : bounds scale = Cof consts (((signingPlan.low : ℝ) - signingPlan.floor - signingPlan.gap) / natUnits) scale := by
    simp only [bounds, signingPlan, makePlan, Nat.cast_ofNat]
  have hA := arith_of signingPlan Plan.rho_pos At120.rho_lt rfl (c7 := scale) checked windows.scale.1
    (by rw [show ((signingPlan.modulus : ℕ) : ℝ) = 769 ^ 4 by norm_num [signingPlan, makePlan, P4, P]]
        exact windows.scale.2)
  rw [← e] at hA
  have hG := gateOfNum2 (numbers s Γ hs _ _) (by simp only [bounds, Cof]; norm_num [consts]) hA
  rw [← tests_eq, show ((shiftCap : ℚ) : ℝ) = 0.04681 by norm_num [shiftCap],
    show ((6853 / 16000 : ℚ) : ℝ) = 0.4283125 by norm_num, show (84 / 5 : ℝ) = 16.8 by norm_num,
    show ((312569 / 500000 : ℚ) : ℝ) = 0.625138 by norm_num, show ((9602 / 10000 : ℚ) : ℝ) = 0.9602 by norm_num] at hG
  push_cast at hG
  exact ⟨⟨_, _, _, by norm_num, le_rfl, by norm_num, hG.mono (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    (by norm_num)⟩, _, hG⟩

/-! ## The step to the game on attempts -/
attribute [local irreducible] valueDistribution acceptRate
/-- The real test at a whole state. -/
def wholeTests : Tests layout {c // Covered s Γ c} (Fin P4) Whole where
  v := (tests s Γ).v
  supp := (tests s Γ).supp
  P0 := (tests s Γ).P0
  g := (tests s Γ).g
  pa k c l ξ := hit true l (statistic s Γ k c (blockSource.x ξ.1)) (ξ.2 k)
  pr k c l ξ := hit false l (statistic s Γ k c (blockSource.x ξ.1)) (ξ.2 k)
def averages : Avg layout wholeSource blockSource parts (wholeTests s Γ) (tests s Γ) where
  F k c l ξ := hit true l (statistic s Γ k c (blockSource.x ξ))
  Fr k c l ξ := hit false l (statistic s Γ k c (blockSource.x ξ))
  v_eq := rfl
  P0_eq := rfl
  g_eq := rfl
  pa_eq _ _ _ _ := rfl
  pr_eq _ _ _ _ := rfl
  pa'_eq _ c l ξ := given_verdict s Γ c.2.1 ξ true l
  pr'_eq _ c l ξ := given_verdict s Γ c.2.1 ξ false l
  F_nonneg _ _ _ _ _ := hit_nonneg ..
  Fr_nonneg _ _ _ _ _ := hit_nonneg ..
theorem whole_ok (hs : KeyTest s) : Inter.Ok (wholeTests s Γ) := by
  obtain ⟨-, zt, G⟩ := meets s Γ hs
  refine ⟨G.g_pos, fun k a l => (G.g_le k a l).trans_lt (by norm_num), G.P0_pos, G.P0_sum,
    fun _ _ _ _ => hit_nonneg .., fun _ _ _ _ => hit_nonneg .., fun k c ξ => ?_⟩
  have e (l : Fin P4) (z m) : hit true l z m + hit false l z m =
      if l = modP4 (m.2.val + (z + signingPlan.maskOf (lam m.1) + signingPlan.offset)) then 1 else 0 := by
    unfold hit
    generalize signingPlan.accepts l (lam m.1) = a
    cases a; exacts [zero_add _, add_zero _]
  simp only [wholeTests, e, sum_ite_eq', mem_univ, if_true]

variable (all : ∀ c, GoodChallenge c → Covered s Γ c)
theorem reads_test : Run.Reads certified wholeSource (wholeTests s Γ) (fun c h => ⟨c, all c h⟩) (fun k => co ∘ slot k) scales
    (fun ω : Draw => plain ω.1) wholeOf (real s Γ) := fun ω k c hc => by
  refine ⟨.pure (verdict s Γ k c (plain ω.1)), fun l => ?_, fun dev u => ?_⟩
  · simp only [wholeTests, wholeOf, hit_state s Γ hc, PMF.pure_apply, apply_ite ENNReal.ofReal, ENNReal.ofReal_one,
      ENNReal.ofReal_zero, eq_comm (a := verdict ..)]
    exact ⟨by congr, by congr⟩
  · have e : scaled scales (co ∘ slot k) (blockSource.x (hidden ω) + placed k (challengeTimes c s)) =
        scaledNonce (nonce (plain ω.1) k) + challengeTimes c s := by
      rw [← scaled_x, ← congrArg (_ + ·) (scaled_placed k (challengeTimes c s))]
      exact Prod.ext (funext fun _ => mul_add ..) (funext fun _ => mul_add ..)
    rw [PMF.pure_bind]
    exact congrArg (fun x => outcome _ _ dev (x - u)) e.symm
theorem reads_simulated (ok : Inter.Ok (wholeTests s Γ)) :
    Run.Reads certified wholeSource (wholeTests s Γ).simulated (fun c h => ⟨c, all c h⟩) (fun k => co ∘ slot k) scales
      (fun ω : Draw => plain ω.1) wholeOf (simulated valueDistribution acceptRate fun k => Γ k - gammaCentre s k) :=
  fun ω k c hc => by
  refine ⟨flag valueDistribution acceptRate (fun k => Γ k - gammaCentre s k) c, fun l => ?_, fun dev u => ?_⟩
  · have at' (b) : flag valueDistribution acceptRate (fun k => Γ k - gammaCentre s k) c (l, b) =
        valueDistribution l * coin ((wholeTests s Γ).g k ⟨c, all c hc⟩ l) b := by
      rw [flag, PMF.bind_apply, tsum_eq_single l fun l' h => by simp [PMF.map_apply, h.symm], neg_mul]
      simp [PMF.map_apply, wholeTests, tests, gammaOffset]
    have P : valueDistribution l = .ofReal ((wholeTests s Γ).P0 k ⟨c, all c hc⟩ l) :=
      (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
    have g0 := (ok.g0 k ⟨c, all c hc⟩ l).le
    have g1 := ENNReal.ofReal_le_one.2 (ok.g1 k ⟨c, all c hc⟩ l).le
    simp only [at', P, coin, PMF.ofFintype_apply, min_eq_left g1, Tests.simulated, if_true, Bool.false_eq_true, if_false,
      ENNReal.ofReal_mul (ok.P0 k ⟨c, all c hc⟩ l).le, ENNReal.ofReal_sub _ g0, ENNReal.ofReal_one, and_self]
  · rw [show wholeSource.x (wholeOf ω) + (wholeTests s Γ).simulated.v k ⟨c, all c hc⟩ = blockSource.x (hidden ω) from
      add_zero _, scaled_x]
    rfl

theorem joined : Joined := fun s Γ hs all blockCap attemptCap B => by
  have ok := whole_ok s Γ hs
  have model : Concl blockSource rho (tests s Γ) 450 blockFactor attemptFactor blockTerm :=
    fun β _ _ A₀ _ μ _ ch hch legal T M few E hE => by
    rw [show (((450 : ℕ) : ℝ) - 1) / (450 : ℕ) = 449 / 450 by norm_num, Nat.cast_ofNat,
      ENNReal.ofReal_rpow_of_nonneg (by unfold blockFactor attemptFactor; positivity) (by norm_num)]
    exact abstractClaim Coordinate (Fin 7) _ (Fin P4) layout mixing signDensity (tests s Γ) (by simp) (by simp) mixes.1
      isSource.1 (meets s Γ hs).1 β A₀ μ ch hch legal T M few E hE
  have run := Run.runBound ⟨blockCap, attemptCap, 0⟩ certified Coordinate Whole Draw _ layout wholeSource rho
    (wholeTests s Γ) _ (fun k => co ∘ slot k) scales _ wholeOf _ _ 450 _ _ _ (fun k => co.injective.comp (slots.1 k))
    (fun _ _ => mem_layout.2 ⟨_, rfl⟩) (noise_le (by norm_num [step_eq]) (by norm_num) (by norm_num [step_eq]))
    (noise_le (by norm_num [step_eq]) (by norm_num) (by norm_num [step_eq]))
    (blocks bare Rejection.lowBand Rejection.bandDamping)
    whole_weight ok (reads_test s Γ all) (reads_simulated s Γ all ok) (by norm_num) (by norm_num [blockFactor])
    (by norm_num [attemptFactor]) (by norm_num [blockTerm])
    (concl_of_model _ _ _ parts rho (by rw [Plan.rho_sq]; norm_num) _ _ (averages s Γ) ok model) B
  rw [show (((450 : ℕ) : ℝ) - 1) / (450 : ℕ) = 449 / 450 by norm_num, Nat.cast_ofNat] at run
  rw [attempts_eq _ _ 0, attempts_eq _ _ 0]
  exact run

/-! ## The rates, and the rounding of Γ -/
theorem zero_passes : KeyTest 0 := by simp [KeyTest, paired_zero, sideSum]
theorem rates : Rates := fun v => by
  obtain ⟨-, zt, G⟩ := meets 0 0 zero_passes
  have z : gammaOffset 0 0 Sign.Ball.chal = 0 := by simp [gammaOffset, Plan.Wit.centre_zero]
  have c : Covered 0 0 Sign.Ball.chal := ⟨Sign.cok_chal, by rw [z]; norm_num⟩
  have e : (tests 0 0).g 0 ⟨_, c⟩ v = acceptRate v := by simp only [tests, z, neg_zero, Real.exp_zero, mul_one]
  rw [value_apply]
  exact ⟨⟨rate_low v, e ▸ G.g_le 0 ⟨_, c⟩ v⟩,
    ENNReal.ofReal_le_ofReal (density_near v).1, ENNReal.ofReal_le_ofReal (density_near v).2⟩
theorem forgetsCentre : ForgetsCentre valueDistribution acceptRate := fun N bits h hb a B => by
  have := Gamma.factor ⟨0, N, bits⟩ { certified with P0 := valueDistribution, g := acceptRate } h hb
    (fun l => (rates l).1.2.trans (by norm_num)) a B
  rwa [zero_add] at this
end Graupel.Lopsided
