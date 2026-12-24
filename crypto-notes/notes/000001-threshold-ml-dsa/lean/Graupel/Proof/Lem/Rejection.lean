import Common.Hops.Proof.RenyiBase
import Graupel.Proof.GammaMain
import Graupel.Proof.Lem.SimulatorNear
import Graupel.Proof.SignCoreFlag
import Graupel.Proof.Top.LiveWeight
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Plan
open Classical Finset Graupel.Proof.Games Mldsa.LawG Mldsa.LawG.Lb Mldsa.LawG.VG
open Graupel.Proof.Sign
open Graupel.Rejection.Abstract (rho)
open Graupel.Proof.Gate (s0 sig eps)
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000

theorem bridgeCount (C : Caps) (E : Engine) {K : ℕ} {Z : Band K} {dS : Fin K → ℂ} {c : ℝ} (cert : Cert Z dS c) {s : Pair}
    (hs : s ∈ testedKey.support) {γ : Gamma} (hγ : γ ∈ (roundedGamma ((engine Z dS E).centre s)).support) (B) :
    (completes C (engine Z dS E) ((engine Z dS E).shot s γ)).chance B ≤
      ((s0 : ℝ) ^ min C.blocks C.tries * (sig : ℝ) ^ C.tries) ^ (1 / 450 : ℝ) *
        (completes C (engine Z dS E) ((engine Z dS E).mock ((engine Z dS E).rounding s γ))).chance B ^ (1 - 1 / 450 : ℝ) +
      (min C.blocks C.tries : ℕ) * (eps : ℝ) := by
  have src := source_holds
  obtain ⟨ok, -, G⟩ := concluded cert hs hγ
  have run := Run.runBound C (engine Z dS E) Co State Seeds Good tries real rho (acts Z dS s γ) _ slot scales _ state _ _ 450
    s0 sig eps src.2.1.1 (fun _ _ => mem_image_of_mem _ (mem_univ _))
    (noise_le (by norm_num [step_eq]) (by norm_num) (by norm_num [step_eq]))
    (noise_le (by norm_num [step_eq]) (by norm_num) (by norm_num [step_eq])) (blocks E Z dS) src.2.2.1 ok
    (reads_real Z dS s γ src E) (reads_mock Z dS s γ src E ok) (by norm_num) (by norm_num [s0]) (by norm_num [sig])
    (by norm_num [eps]) G B
  rw [show (((450 : ℕ) : ℝ) - 1) / (450 : ℕ) = 1 - 1 / 450 by norm_num, Nat.cast_ofNat] at run
  exact run
end Graupel.Proof.Plan

namespace Graupel.Lem.Rejection
open Classical Finset Function
open Common (Pair unif sample each Prog)
open Common (Game Nothing)
open Graupel (RealPair)
open Graupel.Rejection (Outcome slope)
open Graupel (nonce)
open scoped ENNReal

open Graupel.Proof.Sign (Engine)
open Graupel (Rows)
def noRows : Rows := { R := PUnit, Sec := PUnit, secret := pure (), into := id, noise := pure () }
def bare : Engine where
  Val := Unit
  maps _ _ := ()
  inputs _ _ := 0
  nonce _ _ := 0
  gate _ _ _ _ _ := (⟨0, by decide⟩, fun _ => false)
  centre _ _ := 0
  P0 := pure ⟨0, by decide⟩
  g _ := 0
  main := noRows
  sub := noRows
  key _ := 0
  pay _ _ _ := ()
  feed _ _ := ()
def certified : Engine := Plan.engine lowBand bandDamping bare

theorem attempts_eq (blocks tries bits : ℕ) (answer : Answer) :
    attempts blocks tries answer = Sign.completes ⟨blocks, tries, bits⟩ certified answer := by
  unfold attempts Sign.completes
  congr 1
  funext x s
  rcases x with nb | x
  · rfl
  · dsimp only
    rw [attemptsHost]
    cases h : s.1[x.no]? <;> (erw [h]; try rfl)
theorem real_eq (s : Pair) (Γ : Gamma) : real s Γ = certified.shot s Γ := rfl
theorem simulated_eq (s : Pair) (Γ : Gamma) :
    simulated certified.P0 certified.g (fun k => Γ k - gammaCentre s k) = certified.mock (certified.rounding s Γ) := rfl
theorem flags_eq (error : PMF (Fin 128 → ℝ)) (N : ℕ) :
    flags certified.P0 certified.g error N = Sign.flags certified error N := rfl

theorem blockFactor_eq : ((Gate.s0 : ℚ) : ℝ) = blockFactor := by norm_num [Gate.s0, blockFactor]
theorem attemptFactor_eq : ((Gate.sig : ℚ) : ℝ) = attemptFactor := by norm_num [Gate.sig, attemptFactor]
theorem blockTerm_eq : ((Gate.eps : ℚ) : ℝ) = blockTerm := by norm_num [Gate.eps, blockTerm]
theorem blockFactor_nonneg : 0 ≤ blockFactor := by norm_num [blockFactor]
theorem attemptFactor_nonneg : 0 ≤ attemptFactor := by norm_num [attemptFactor]
theorem blockTerm_nonneg : 0 ≤ blockTerm := by norm_num [blockTerm]

theorem simulates : Rejection.Simulates certified.P0 certified.g := fun blocks tries s hs Γ hΓ B => by
  have h := Plan.bridgeCount ⟨blocks, tries, 0⟩ bare Head.certified hs hΓ B
  rw [blockFactor_eq, attemptFactor_eq, blockTerm_eq, show (1 - 1 / 450 : ℝ) = 449 / 450 by norm_num] at h
  rw [attempts_eq blocks tries 0, attempts_eq blocks tries 0, real_eq, simulated_eq]
  exact h
theorem fullCount : FullCount := fun B M hM => by
  obtain ⟨n1, n2⟩ := Gate.numbers B M hM
  rw [blockFactor_eq, attemptFactor_eq] at n1
  rw [blockTerm_eq] at n2
  exact ⟨n1, n2⟩

section Hidden
open Common
open Common.Hop (val)
open Graupel.Proof.Sign (chance_bare val_le_one lift_bound)
variable {S : Type} (blocks tries : ℕ)

theorem ind_le (b : Bool) : indB b ≤ 1 := by cases b <;> simp [indB]
theorem hidden_val (answer : S → Answer) (γ : S) (P : Prog Call Call.Reply Bool) (t : List PlainBlock × List (ℕ × Fin 7)) :
    Hop.val (fun x s => fixed (fun _ => ()) ((fun r => (r.1, s.1, r.2)) <$> attemptsHost blocks tries (answer s.1) x s.2))
      (fun b _ => indB b) P (γ, t) =
      Hop.val (fun x s => fixed (fun _ => ()) (attemptsHost blocks tries (answer γ) x s)) (fun b _ => indB b) P t := by
  induction P generalizing t with
  | ret a => exact (val_ret ..).trans (val_ret (fun x s => fixed (fun _ => ()) (attemptsHost blocks tries (answer γ) x s))
      (fun b _ => indB b) a t).symm
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b t)).trans (val_draw ..).symm)
  | ask x k ih =>
    rw [val_ask, val_ask]
    rw [fixed_map, Core.avg_map]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem attempts_chance (a : Answer) (B : Unit → Prog Call Call.Reply Bool) :
    (attempts blocks tries a).chance B =
      (Hop.val (fun x s => fixed (fun _ => ()) (attemptsHost blocks tries a x s)) (fun b _ => indB b) (B ()) ([], [])).toReal := by
  unfold attempts
  rw [chance_bare]
  exact congrArg _ (PMF.pure_bind _ _ ▸ Core.avg_bind' _ _ _ |>.trans (by simp [avg, PMF.pure_apply]))
theorem hidden_chance (secret : PMF S) (answer : S → Answer) (B : Unit → Prog Call Call.Reply Bool) :
    (hiddenAttempts blocks tries secret answer).chance B = (avg secret fun γ =>
      Hop.val (fun x s => fixed (fun _ => ()) (attemptsHost blocks tries (answer γ) x s)) (fun b _ => indB b) (B ()) ([], [])).toReal := by
  unfold hiddenAttempts
  rw [chance_bare, fixed_map, show fixed (fun _ => ()) (sample secret : Prog Empty Nothing S) = secret from PMF.bind_pure secret,
    Core.avg_map]
  exact congrArg _ (congrArg _ (funext fun γ => hidden_val blocks tries answer γ _ _))

theorem serveFlags_eq (bits : ℕ) : serveFlags blocks tries = Sign.flagging ⟨blocks, tries, bits⟩ certified := by
  unfold serveFlags Sign.flagging
  funext x s
  rcases x with nb | x
  · rfl
  · dsimp only
    cases h : s.1[x.no]? <;> (erw [h]; try rfl)

theorem keyFree : KeyFree certified.P0 certified.g := fun blocks tries bits hT hb s hs B => by
  have F0 : 0 ≤ (blockFactor ^ min blocks tries * attemptFactor ^ tries) ^ (1 / 450 : ℝ) :=
    Real.rpow_nonneg (mul_nonneg (pow_nonneg blockFactor_nonneg _) (pow_nonneg attemptFactor_nonneg _)) _
  have a0 : 0 ≤ ((min blocks tries : ℕ) : ℝ) * blockTerm := mul_nonneg (Nat.cast_nonneg _) blockTerm_nonneg
  have top (a : Answer) : Hop.val (fun x u => fixed (fun _ => ()) (attemptsHost blocks tries a x u)) (fun b _ => indB b) (B ())
      ([], []) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (val_le_one (fun b _ => ind_le b) _ _)
  have step : ∀ γ ∈ (roundedGamma (gammaCentre s)).support,
      Hop.val (fun x u => fixed (fun _ => ()) (attemptsHost blocks tries (real s γ) x u)) (fun b _ => indB b) (B ()) ([], []) ≤
        ENNReal.ofReal ((blockFactor ^ min blocks tries * attemptFactor ^ tries) ^ (1 / 450 : ℝ)) *
          Hop.val (fun x u => fixed (fun _ => ()) (attemptsHost blocks tries
            (simulated certified.P0 certified.g fun k => γ k - gammaCentre s k) x u)) (fun b _ => indB b) (B ()) ([], []) ^
              (449 / 450 : ℝ) + ENNReal.ofReal (((min blocks tries : ℕ) : ℝ) * blockTerm) := fun γ hγ => by
    have h := simulates blocks tries s hs γ hγ B
    rw [attempts_chance, attempts_chance] at h
    exact (lift_bound (top _) (top _) F0 a0 (by norm_num)).1 h
  have sim (ρ : Fin 128 → ℝ) : Hop.val (fun x u => fixed (fun _ => ()) (attemptsHost blocks tries
      (simulated certified.P0 certified.g ρ) x u)) (fun b _ => indB b) (B ()) ([], []) =
      Hop.val (Sign.flagLaw ⟨blocks, tries, bits⟩ certified) (fun b _ => indB b) (simulator blocks tries B ()) (ρ, 0) := by
    have e := (attempts_chance blocks tries (simulated certified.P0 certified.g ρ) B).symm.trans
      ((congrArg (fun G => Game.chance G B) (attempts_eq blocks tries bits _)).trans
        (Sign.completes_eq ⟨blocks, tries, bits⟩ certified (certified.mock ρ) B))
    rw [ENNReal.toReal_eq_toReal_iff' (top _) (ne_top_of_le_ne_top ENNReal.one_ne_top
      (val_le_one (fun b _ => ind_le b) _ _))] at e
    rw [e, Sign.flagged, simulator, serveFlags_eq blocks tries bits, Sign.val_map]
    rfl
  have W : (flags certified.P0 certified.g ((roundedGamma (gammaCentre s)).map fun γ k => γ k - gammaCentre s k) tries).chance
      (simulator blocks tries B) = (avg (roundedGamma (gammaCentre s)) fun γ => Hop.val (fun x u => fixed (fun _ => ()) (attemptsHost blocks
        tries (simulated certified.P0 certified.g fun k => γ k - gammaCentre s k) x u)) (fun b _ => indB b) (B ()) ([], [])).toReal := by
    rw [flags_eq]
    refine (Sign.flags_eq ⟨blocks, tries, bits⟩ certified _ _).trans (congrArg _ ?_)
    rw [Core.avg_map]
    exact congrArg _ (funext fun γ => (sim _).symm)
  have factor := Gamma.factor ⟨blocks, tries, bits⟩ certified hT hb
    (fun l => (Gamma.capped bare _ _ _ _ Head.certified l).2.trans (by norm_num)) (gammaCentre s) (simulator blocks tries B)
  rw [zero_add] at factor
  rw [hidden_chance]
  have wtop : (avg (roundedGamma (gammaCentre s)) fun γ => Hop.val (fun x u => fixed (fun _ => ()) (attemptsHost blocks tries
      (simulated certified.P0 certified.g fun k => γ k - gammaCentre s k) x u)) (fun b _ => indB b) (B ()) ([], [])) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun _ _ => val_le_one (fun b _ => ind_le b) _ _).trans (Core.avg_const _ _).le)
  have htop : (avg (roundedGamma (gammaCentre s)) fun γ => Hop.val (fun x u => fixed (fun _ => ()) (attemptsHost blocks tries
      (real s γ) x u)) (fun b _ => indB b) (B ()) ([], [])) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun _ _ => val_le_one (fun b _ => ind_le b) _ _).trans (Core.avg_const _ _).le)
  have joined := (lift_bound (θ := 449 / 450) htop wtop F0 a0 (by norm_num)).2 (by
    refine (avg_le_avg step).trans ?_
    rw [Core.avg_add, Core.avg_mul, Core.avg_const]
    exact add_le_add (mul_le_mul' le_rfl (Moment.jensen (θ := 449 / 450) _ _ (by norm_num) (by norm_num))) le_rfl)
  rw [← W] at joined
  have base : 0 ≤ (flags certified.P0 certified.g ((roundedGamma (gammaCentre s)).map fun γ k => γ k - gammaCentre s k) tries).chance
      (simulator blocks tries B) := by rw [W]; exact ENNReal.toReal_nonneg
  exact joined.trans (add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow base factor (by norm_num)) F0) le_rfl)
end Hidden
theorem engine_P0 {K : ℕ} (Z : Band K) (dS : Fin K → ℂ) (E : Sign.Engine) :
    (Plan.engine Z dS E).P0 = bandDistribution Z dS := by simp only [Plan.engine]
theorem engine_g {K : ℕ} (Z : Band K) (dS : Fin K → ℂ) (E : Sign.Engine) :
    (Plan.engine Z dS E).g = fun l : Fin P4 => TestPlan.acceptedMass signingPlan noiseChance l /
      bandDensity signingPlan Z dS l := by simp only [Plan.engine]
theorem value_eq : certified.P0 = valueDistribution := engine_P0 _ _ _
theorem rate_eq : certified.g = acceptRate := engine_g _ _ _

theorem claim : Claim := by
  have small := Gamma.capped bare _ _ _ _ Head.certified
  have near := valueNearUniform
  unfold Claim
  rw [← value_eq, ← rate_eq]
  refine ⟨fun l => ⟨Graupel.Live.weight_low l, (small l).2⟩, near, fullCount, simulates,
    fun N bits h hb a B => ?_, keyFree⟩
  have := Gamma.factor ⟨0, N, bits⟩ certified h hb (fun l => (small l).2.trans (by norm_num)) a B
  rwa [zero_add] at this
end Graupel.Lem.Rejection
