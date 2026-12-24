import Graupel.Proof.GPlanUse
import Graupel.Proof.Gauss.Lemmas.RimeGResp
open Common Graupel.Proof.Figures Graupel.Rejection Graupel.Rejection.Abstract
noncomputable section
namespace Graupel.Proof.Plan
open Classical Finset Function Graupel.Proof.Games Mldsa.LawG Mldsa.LawG.Lb Mldsa.LawG.VG
open Graupel.Proof.Sign (Engine)
open Graupel.Rejection.Abstract (rho)
open Graupel.Proof.Gate (Hidden source)
open Graupel.Proof.Run (Reads scaled)
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000

theorem extra_nonneg (k ξ m) : 0 ≤ extra k ξ m := mul_nonneg (prod_nonneg fun _ _ =>
  mul_nonneg (Mask.k1_nonneg fixed0 fixed1 ..) (Mask.k1_nonneg fixed0 fixed1 ..)) (headLaw_nonneg _)
theorem extra_sum (k ξ) : ∑ m, extra k ξ m = 1 := by
  simp only [Fintype.sum_prod_type, extra, ← mul_sum, headLaw_sum, mul_one]
  exact Mask.κ_sum fixed0 fixed1 k ξ.1
def real : Abstract.Source State Co where
  w := weightOf
  x := vectorOf
  w_nonneg ξ := mul_nonneg ((Gate.source mixer signLaw).w_nonneg _) (prod_nonneg fun _ _ => extra_nonneg ..)
  sum_w := by
    rw [Fintype.sum_prod_type, ← (Gate.source mixer signLaw).sum_w]
    refine sum_congr rfl fun ξ _ => ?_
    simp only [weightOf]
    rw [← mul_sum, ← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun k m => extra k ξ m]
    simp only [extra_sum, prod_const_one, mul_one]
def splits (h : Slots) : Split tries real (Gate.source mixer signLaw) (Mask.Mk × Fin P4) where
  e := .refl _
  κ := extra
  κ_nonneg := extra_nonneg
  κ_sum := extra_sum
  w_eq _ := rfl
  x_eq ξ := (Mask.split fixed0 fixed1 VU.LU rho mixer tries h.2).x_eq (ξ.1, fun k => (ξ.2 k).1)

variable {K : ℕ} (Z : Band K) (dS : Fin K → ℂ) (s : Pair) (γ : Gamma)
def hit (b : Bool) (l : Fin P4) (z : ℤ) (m : Mask.Mk × Fin P4) : ℝ :=
  if signingPlan.accepts l (lam m.1) = b then (if l = modP4 (m.2.val + (z + signingPlan.maskOf (lam m.1) + signingPlan.offset)) then 1 else 0) else 0
theorem hit_nonneg (b l z m) : 0 ≤ hit b l z m := by unfold hit; split_ifs <;> norm_num
abbrev model := (use Z dS s γ).acts signingPlan noiseChance (Gate.source mixer signLaw)
def acts : Tests tries Good (Fin P4) State :=
  { v := (model Z dS s γ).v, supp := (model Z dS s γ).supp, P0 := (model Z dS s γ).P0, g := (model Z dS s γ).g
    pa := fun k c l ξ => hit true l ((use Z dS s γ).Sint k c (real.x ξ)) (ξ.2 k)
    pr := fun k c l ξ => hit false l ((use Z dS s γ).Sint k c (real.x ξ)) (ξ.2 k) }
theorem acts_total (k c ξ) : ∑ l, ((acts Z dS s γ).pa k c l ξ + (acts Z dS s γ).pr k c l ξ) = 1 := by
  have e (l : Fin P4) (z m) : hit true l z m + hit false l z m =
      if l = modP4 (m.2.val + (z + signingPlan.maskOf (lam m.1) + signingPlan.offset)) then 1 else 0 := by
    unfold hit
    generalize signingPlan.accepts l (lam m.1) = a
    cases a; exacts [zero_add _, add_zero _]
  simp only [acts, e, sum_ite_eq', mem_univ, if_true]
theorem mean_hit (b : Bool) (k ξ) (l : Fin P4) (z : ℤ) : ∑ m, extra k ξ m * hit b l z m =
    ∑ i, if signingPlan.accepts l i = b then maskLaw k ξ.1 i * noiseChance (signingPlan.arg l i - z) else 0 := by
  have e (i : Fin (2 ^ signingPlan.maskBits)) : noiseChance (signingPlan.arg l i - z) = noiseChance (l.val - (z + signingPlan.maskOf i + signingPlan.offset)) :=
    (VgwinP.per_emod headLaw_per _ z).trans (congrArg _ (by ring))
  simp only [← mul_ite_zero, e]
  rw [sum_maskLaw, Fintype.sum_prod_type]
  refine sum_congr rfl fun μ _ => ?_
  simp only [extra, mul_assoc, ← mul_sum, hit]
  split_ifs
  · rw [sum_heads]
  · simp
theorem sint_split (h : Slots) (k c) (ξ : State) :
    (use Z dS s γ).Sint k c (real.x ξ) = (use Z dS s γ).Sint k c ((Gate.source mixer signLaw).x ξ.1) := by
  obtain ⟨z, hz⟩ := whole ξ.1.1 ξ.1.2
  have hy (p) : (Gate.source mixer signLaw).x ξ.1 (slot k p) =
      grain * flat (fun i => z (slot k (.inl i)), fun i => z (slot k (.inr i))) p := by cases p <;> exact hz _
  rw [sint_eq Z dS s γ (h.1 k) c hy, sint_eq Z dS s γ (h.1 k) c fun p =>
    ((splits h).x_eq ξ k _ (mem_image_of_mem _ (mem_univ p))).trans (hy p)]
def averaged (h : Slots) : Avg tries real _ (splits h) (acts Z dS s γ) (model Z dS s γ) where
  F k c l ξ := hit true l ((use Z dS s γ).Sint k c ((Gate.source mixer signLaw).x ξ))
  Fr k c l ξ := hit false l ((use Z dS s γ).Sint k c ((Gate.source mixer signLaw).x ξ))
  v_eq := rfl
  P0_eq := rfl
  g_eq := rfl
  pa_eq k c l ξ := congrArg (hit true l · _) (sint_split Z dS s γ h k c ξ)
  pr_eq k c l ξ := congrArg (hit false l · _) (sint_split Z dS s γ h k c ξ)
  pa'_eq k c l ξ := by
    show TestPlan.acceptedSum signingPlan noiseChance (maskLaw k ξ.1) l _ = ∑ m, extra k ξ m * hit true l _ m
    rw [mean_hit, TestPlan.acceptedSum]
  pr'_eq k c l ξ := by
    show rejSum signingPlan noiseChance (maskLaw k ξ.1) l _ = ∑ m, extra k ξ m * hit false l _ m
    rw [mean_hit, rejSum]
    exact sum_congr rfl fun i _ => by generalize signingPlan.accepts l i = a; cases a <;> rfl
  F_nonneg _ _ _ _ _ := hit_nonneg ..
  Fr_nonneg _ _ _ _ _ := hit_nonneg ..

theorem scaled_nonce (h : Nonces) (ω k) : scaled scales (slot k) (real.x (state ω)) = scaledNonce (nonce (blockOf ω.1) k) := by
  have g := grain_pos.ne'
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [scaled, real, h ω k, scaledNonce, flat, Sum.elim_inl, Sum.elim_inr, scales, step, ← grain.eq_def] <;>
    field_simp
  ring
theorem scaled_shift {k} (inj : Injective (slot k)) (c) : scaled scales (slot k) (shift k c s) = challengeTimes c s := by
  have g := grain_pos.ne'
  have : step ≠ 0 := by norm_num [step_eq]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [scaled, shift, inj.extend_apply, shiftAt, challengeTimes, Sum.elim_inl, Sum.elim_inr, scales] <;> field_simp
theorem scaled_add (W e) (x y : Co → ℝ) : scaled W e (x + y) = scaled W e x + scaled W e y :=
  Prod.ext (funext fun _ => mul_add ..) (funext fun _ => mul_add ..)
theorem reads_real (src : Source) (E : Engine) : Run.Reads (engine Z dS E) real (acts Z dS s γ) (fun c h => ⟨c, h⟩) slot scales
    (fun ω : Seeds => blockOf ω.1) state ((engine Z dS E).shot s γ) := fun ω k c hc => by
  obtain ⟨-, slots, -, nonces, masks⟩ := src
  set v := rejectionTest (blockOf ω.1) k c s γ with hv
  have z := sint_eq Z dS s γ (slots.1 k) ⟨c, hc⟩ (y := real.x (state ω)) (nonces ω k)
  have i : (lam ((state ω).2 k).1).val = maskBits (blockOf ω.1) k := (lam_val _).trans (masks ω k).symm
  have e (b l) : hit b l (logRatio (nonce (blockOf ω.1) k) c s γ) ((state ω).2 k) =
      if (l, b) = (v.1, v.2 (rangeOf v.1)) then 1 else 0 := by
    have r : modP4 (((state ω).2 k).2.val + (logRatio (nonce (blockOf ω.1) k) c s γ + signingPlan.maskOf (lam ((state ω).2 k).1) +
        signingPlan.offset)) = v.1 := residue_eq.2 (by
      rw [samePlan.2.2.2.1, i]
      exact (congrArg (fun x => (x + _) % _) (residue_cast _)).trans
        ((Int.emod_add_emod ..).trans (congrArg (· % _) (by rw [samePlan.2.2.1]; push_cast; ring))))
    rw [hit, r, acc_eq, i, ← ite_and]
    exact if_congr ⟨fun h => Prod.ext h.2 (h.2 ▸ h.1.symm), fun h => by cases h; exact ⟨rfl, rfl⟩⟩ rfl rfl
  refine ⟨.pure (v.1, v.2 (rangeOf v.1)), fun l => ?_, fun dev u => ?_⟩
  · simp only [acts, z, e, PMF.pure_apply, apply_ite ENNReal.ofReal, ENNReal.ofReal_one, ENNReal.ofReal_zero]
    exact ⟨by congr, by congr⟩
  · rw [PMF.pure_bind, scaled_add, scaled_nonce nonces]
    exact congrArg (fun x => outcome _ _ dev (_ + x - u)) (scaled_shift s (slots.1 k) c).symm
theorem labels_apply (one : ∑ l : Fin P4, ENNReal.ofReal (bandDensity signingPlan Z dS l) = 1) (l : Fin P4) :
    bandDistribution Z dS l = .ofReal (bandDensity signingPlan Z dS l) := by rw [bandDistribution, dif_pos one, PMF.ofFintype_apply]
theorem reads_mock (src : Source) (E : Engine) (ok : Inter.Ok (acts Z dS s γ)) :
    Run.Reads (engine Z dS E) real (acts Z dS s γ).simulated (fun c h => ⟨c, h⟩) slot scales (fun ω : Seeds => blockOf ω.1) state
      ((engine Z dS E).mock ((engine Z dS E).rounding s γ)) := fun ω k c hc => by
  refine ⟨(engine Z dS E).flag ((engine Z dS E).rounding s γ) c, fun l => ?_, fun dev u => ?_⟩
  · have P (l) : (engine Z dS E).P0 l = .ofReal ((acts Z dS s γ).P0 k ⟨c, hc⟩ l) := by
      have one : ∑ l : Fin P4, ENNReal.ofReal (bandDensity signingPlan Z dS l) = 1 := by
        refine (ENNReal.ofReal_sum_of_nonneg fun l _ => (ok.P0 k ⟨c, hc⟩ l).le).symm.trans ?_
        rw [ok.Ps k ⟨c, hc⟩, ENNReal.ofReal_one]
      rw [show (engine Z dS E).P0 = bandDistribution Z dS by simp only [engine], labels_apply Z dS one]; rfl
    have g : (engine Z dS E).g l * Real.exp (-Rejection.slope * ∑ i, autocorrelation c i * (engine Z dS E).rounding s γ i) =
        (acts Z dS s γ).g k ⟨c, hc⟩ l := by
      rw [neg_mul, mul_comm]; exact (mul_div_assoc ..).symm
    have at' (b) : (engine Z dS E).flag ((engine Z dS E).rounding s γ) c (l, b) =
        (engine Z dS E).P0 l * Figures.coin ((acts Z dS s γ).g k ⟨c, hc⟩ l) b := by
      rw [Engine.flag, PMF.bind_apply, tsum_eq_single l fun l' h => by simp [PMF.map_apply, h.symm], g]
      simp [PMF.map_apply]
    have g0 := (ok.g0 k ⟨c, hc⟩ l).le
    have g1 := ENNReal.ofReal_le_one.2 (ok.g1 k ⟨c, hc⟩ l).le
    simp only [at', P, Figures.coin, Mldsa.Rime.coin_true, Mldsa.Rime.coin_false, min_eq_left g1, Tests.simulated,
      ENNReal.ofReal_mul (ok.P0 k ⟨c, hc⟩ l).le, ENNReal.ofReal_sub _ g0, ENNReal.ofReal_one, and_self]
  · rw [show real.x (state ω) + (acts Z dS s γ).simulated.v k ⟨c, hc⟩ = real.x (state ω) from add_zero _, scaled_nonce src.2.2.2.1]
    rfl
end Graupel.Proof.Plan
