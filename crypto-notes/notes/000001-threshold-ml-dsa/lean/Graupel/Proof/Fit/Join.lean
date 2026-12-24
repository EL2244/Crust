import Graupel.Proof.Fit.Tests
import Graupel.Proof.Lem.Rejection
/-! # From the abstract game at the fitted tests to the game on attempts

The whole state of a block adds each attempt's mask and noise to the hidden state, so that the real test is a function of
it. A strategy uses each position once, so the game on whole states has the distribution of the game on hidden states. A
run of the game on attempts is a strategy in the game on whole states. -/
noncomputable section
namespace Graupel.Rejection.Fit
open Classical Finset Function Common Graupel.Rejection.Abstract Graupel.Proof Graupel.Proof.Plan
open Mldsa.LawG Mldsa.LawG.Lb Mldsa.LawG.VG
open Graupel.Proof.Run (scaled)
open Graupel.Lem.Rejection (certified bare attempts_eq)
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000
attribute [local irreducible] valueDistribution acceptRate
variable (s : Pair) (Γ : Gamma)

/-! ## The whole state -/
abbrev Whole := Hidden Coordinate × (Fin 7 → Mask.Mk × Fin P4)
def wholeOf (ω : Draw) : Whole := (hidden ω, (state ω).2)
def wholeSource : Source Whole Coordinate where
  w ξ := blockSource.w ξ.1 * ∏ k, Plan.extra k (back ξ.1) (ξ.2 k)
  x ξ := blockSource.x ξ.1
  w_nonneg ξ := mul_nonneg (blockSource.w_nonneg _) (prod_nonneg fun _ _ => extra_nonneg ..)
  sum_w := by
    rw [Fintype.sum_prod_type, ← blockSource.sum_w]
    refine sum_congr rfl fun ξ _ => ?_
    dsimp only
    rw [← mul_sum, ← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun k m => Plan.extra k (back ξ) m]
    simp only [extra_sum, prod_const_one, mul_one]
theorem whole_weight (ξ) : ENNReal.ofReal (wholeSource.w ξ) = (unif Draw).map wholeOf ξ := by
  rw [unif_map, prob_congr fun ω => Prod.ext_iff (x := wholeOf ω)]
  exact congrArg _ ((congrArg (· * _) (w_eq _)).trans (joint ξ.1 ξ.2).symm)
def parts : Split layout wholeSource blockSource (Mask.Mk × Fin P4) :=
  ⟨.refl _, fun k ξ => Plan.extra k (back ξ), fun _ _ => extra_nonneg _ _, fun _ _ => extra_sum .., fun _ => rfl,
    fun _ _ _ _ => rfl⟩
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

/-! ## An attempt, read in the units of the source -/
theorem scaled_placed (k y) : scaled scales (co ∘ slot k) (placed k y) = y := by
  have := rho_pos.ne'; have := scales_pos.1.ne'; have := scales_pos.2.ne'
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [scaled, Function.comp_apply, placed_slot, width_eq, Sum.elim_inl, Sum.elim_inr] <;> field_simp
theorem scaled_x (ω : Draw) (k) :
    scaled scales (co ∘ slot k) (blockSource.x (hidden ω)) = scaledNonce (nonce (plain ω.1) k) := by
  rw [← scaled_placed k (scaledNonce _), ← nonces ω k]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [scaled, Function.comp_apply, Abstract.restrict, if_pos (mem_layout.2 ⟨_, rfl⟩)]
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

theorem joins : Joins := fun s Γ hs all a b t ha hb ht bound blockCap attemptCap B => by
  have ok := whole_ok s Γ hs
  have model : Concl blockSource rho (tests s Γ) 450 a b t := fun β _ _ A₀ _ μ _ ch hch legal T M few E hE => by
    rw [show (((450 : ℕ) : ℝ) - 1) / (450 : ℕ) = 449 / 450 by norm_num, Nat.cast_ofNat,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    exact bound β A₀ μ ch hch legal T M few E hE
  have run := Run.runBound ⟨blockCap, attemptCap, 0⟩ certified Coordinate Whole Draw _ layout wholeSource rho
    (wholeTests s Γ) _ (fun k => co ∘ slot k) scales _ wholeOf _ _ 450 a b t (fun k => co.injective.comp (slots.1 k))
    (fun _ _ => mem_layout.2 ⟨_, rfl⟩) (noise_le (by norm_num [step_eq]) (by norm_num) (by norm_num [step_eq]))
    (noise_le (by norm_num [step_eq]) (by norm_num) (by norm_num [step_eq])) (blocks bare lowBand bandDamping)
    whole_weight ok (reads_test s Γ all) (reads_simulated s Γ all ok) (by norm_num) ha hb ht
    (concl_of_model _ _ _ parts rho (by rw [rho_sq]; norm_num) _ _ (averages s Γ) ok model) B
  rw [show (((450 : ℕ) : ℝ) - 1) / (450 : ℕ) = 449 / 450 by norm_num, Nat.cast_ofNat] at run
  rw [attempts_eq _ _ 0, attempts_eq _ _ 0]
  exact run

/-! ## The joined bound, from the public claims alone -/
theorem joined_of (abstract : Abstract.Claim) (mixes : Mixes) (isSource : IsSource) (meets : Meets) (joins : Joins) :
    Joined := fun s Γ hs all =>
  joins s Γ hs all _ _ _ (by norm_num [blockFactor]) (by norm_num [attemptFactor]) (by norm_num [blockTerm])
    (abstract Coordinate (Fin 7) _ (Fin P4) layout mixing signDensity (tests s Γ) (by simp) (by simp) mixes.1 isSource.1
      (meets s Γ hs).1)
theorem simulates_of (joined : Joined) (dealer : DealerCovered) : Simulates valueDistribution acceptRate :=
  fun blockCap attemptCap s hs Γ hΓ =>
    joined s Γ (given_meets ⟨0, zero_passes⟩ hs) (fun c hc => (dealer s Γ hΓ c hc).2) blockCap attemptCap

theorem claim : Claim := ⟨mixes, isSource, nonces, places, independent, maskNearUniform, meets, nearCovered, dealerCovered,
  joins, joined_of Lem.Abstract.claim mixes isSource meets joins⟩
end Graupel.Rejection.Fit
