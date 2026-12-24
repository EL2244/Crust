import Graupel.Proof.Lem.Rejection
import Graupel.Witness.Fit
import Graupel.Witness.Tamper.Every
import Graupel.Witness.Tamper.LongSpec
/-! # Graupel after a tampered key generation: the control on a long value, proved -/
noncomputable section
namespace Graupel.Tamper.Long
open Classical Finset Common Graupel.Rejection Graupel.Rejection.Abstract Graupel.Rejection.Fit
open Graupel.Proof Graupel.Proof.Plan Mldsa.LawG Mldsa.LawG.VG
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000

/-! ## The rejection test -/
section
attribute [local irreducible] valueDistribution
theorem fair_of {s Γ c} (hs : KeyTest s) (hc : Covered s Γ c) : FairAt s Γ c := by
  obtain ⟨b, top, zt, b0, b1, bt, G⟩ := (meets s Γ hs).1
  let a : {c // Covered s Γ c} := ⟨c, hc⟩
  exact ⟨fun k => (tests s Γ).P0 k a, fun k => (tests s Γ).g k a, b, top, fun k _ => zt k a, b0, b1, bt, fun j _ => G.v_le j a,
    fun j _ => G.P0_pos j a, fun j _ => G.P0_sum j a, fun j _ => G.g_pos j a, fun j _ => G.g_le j a, fun j _ => G.c_le j a,
    fun j _ => G.pa_nonneg j a, fun j _ => G.pr_nonneg j a, fun j _ => G.total j a, fun j _ => G.window j a, fun j _ => G.above_le j a,
    fun j _ => G.above_ge j a, fun j _ => G.zt_meas j a, fun j _ => G.zt_dep j a, fun j _ => G.zt_le j a, fun j _ => G.zt_sum j a,
    fun j _ => G.zt_res j a, fun j _ => G.label j a⟩
theorem accepts_ge {s Γ c} (hs : KeyTest s) (hc : GoodChallenge c) (lo : 2 ^ 34 - 2 ^ 27 ≤ logRatio 0 c s Γ)
    (hi : logRatio 0 c s Γ ≤ 2 ^ 34 + 2 ^ 27) (l : Fin P4) : 0.57 * bandDensity signingPlan lowBand bandDamping l ≤
      chanceGiven (fun _ => true, 0) (Fit.verdict s Γ 0 c · = (l, true)) := by
  have stat : statistic s Γ 0 c (blockSource.x (fun _ => true, 0)) = logRatio 0 c s Γ := by
    rw [statistic, stat_at s Γ hc (x := 0) fun p => by rw [x_zero]; cases p <;> simp [flat], Int.floor_intCast]
  rw [given_verdict s Γ hc, mean_hit, stat]
  generalize logRatio 0 c s Γ = z at lo hi
  have lo' : (0.27 : ℝ) ≤ z / natUnits := by
    have : ((2 ^ 34 - 2 ^ 27 : ℤ) : ℝ) ≤ z := by exact_mod_cast lo
    rw [le_div_iff₀ (by norm_num [natUnits])]; norm_num [natUnits] at this ⊢; linarith
  have hi' : z / natUnits ≤ (0.28 : ℝ) := by
    have : (z : ℝ) ≤ ((2 ^ 34 + 2 ^ 27 : ℤ) : ℝ) := by exact_mod_cast hi
    rw [div_le_iff₀ (by norm_num [natUnits])]; norm_num [natUnits] at this ⊢; linarith
  have win := (numbers s Γ hs 0 0).winA l l.2 z (by simp only [Gate.bounds, Cof]; norm_num [Gate.consts] at lo' ⊢; linarith)
    (hi'.trans (by simp only [Gate.bounds, Cof]; norm_num [natUnits]))
  have mask : 0.999 * signingPlan.acceptedSum noiseChance signingPlan.uniformWeight l z ≤
      ∑ i, if signingPlan.accepts l i = true then maskLaw 0 (Fit.back (fun _ => true, 0)).1 i * noiseChance (signingPlan.arg l i - z) else 0 := by
    rw [TestPlan.acceptedSum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    split_ifs
    swap; · simp
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (headLaw_nonneg _)
    have := (abs_le.1 (maskLaw_near 0 (Fit.back (fun _ => true, 0)).1 i)).1
    norm_num [TestPlan.uniformWeight, signingPlan, makePlan] at this ⊢
    linarith
  refine le_trans ?_ mask
  have rate : 0.455 ≤ acceptRate l := (Lem.Rejection.claim.1 l).1
  have pos := Lem.Rejection.density_pos l
  rw [acceptRate, le_div_iff₀ pos] at rate
  have e : 1.27 ≤ Real.exp (z / natUnits) := by linarith [Real.add_one_le_exp (z / natUnits)]
  have small : Gate.bounds Head.scale 3 + Gate.bounds Head.scale 4 * |(z : ℝ) / natUnits| ≤ 0.001 := by
    rw [abs_of_nonneg (by linarith)]
    simp only [Gate.bounds, Cof]; norm_num [Gate.consts] at hi' ⊢; linarith
  generalize signingPlan.acceptedMass noiseChance l = m at win rate
  have m0 : 0 ≤ m := by linarith
  have := (abs_le.1 (win.trans (mul_le_mul_of_nonneg_right small (by positivity)))).1
  nlinarith [mul_le_mul_of_nonneg_right e m0]
theorem accepts_le {V : Type} {A : Tests layout V (Fin P4) (Hidden Coordinate)} (h : Fair blockSource A) (k a ε) :
    ∑ l, A.pa k a l (ε, 0) ≤ 0.568 := by
  have w (l) := window_zero h k a l ε
  obtain ⟨_, _, _, -, -, -, G⟩ := h
  refine (sum_le_sum fun l _ => ?_).trans_eq ((mul_sum ..).symm.trans ((congrArg _ (G.P0_sum k a)).trans (mul_one _)))
  obtain ⟨p, near⟩ := w l
  have e : Real.exp (-(normSq (A.v k a) / (2 * rho ^ 2))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
  have u := mul_le_mul_of_nonneg_left e p.le
  have b := mul_le_mul_of_nonneg_left (G.g_le k a l) (G.P0_pos k a l).le
  have c := G.P0_pos k a l
  have := (abs_le.1 near).2
  generalize A.P0 k _ l * A.g k _ l * _ = x at *
  norm_num at this b ⊢
  linarith
theorem not_fair {s Γ c} (hs : KeyTest s) (hc : GoodChallenge c) (lo : 2 ^ 34 - 2 ^ 27 ≤ logRatio 0 c s Γ)
    (hi : logRatio 0 c s Γ ≤ 2 ^ 34 + 2 ^ 27) (A : Tests layout Unit (Fin P4) (Hidden Coordinate))
    (pa : ∀ k v ξ, A.pa k () v ξ = chanceGiven ξ (Fit.verdict s Γ k c · = (v, true))) : ¬ Fair blockSource A := fun fair => by
  have one : ∑ l : Fin P4, bandDensity signingPlan lowBand bandDamping l = 1 := by
    have := congrArg ENNReal.toReal Lem.Rejection.density_one
    rwa [← ENNReal.ofReal_sum_of_nonneg fun l _ => (Lem.Rejection.density_pos l).le,
      ENNReal.toReal_ofReal (sum_nonneg fun l _ => (Lem.Rejection.density_pos l).le), ENNReal.toReal_one] at this
  have up := accepts_le fair 0 () fun _ => true
  simp only [pa] at up
  have := ((congrArg (0.57 * ·) one).symm.trans (mul_sum ..)).trans_le ((sum_le_sum fun l _ => accepts_ge hs hc lo hi l).trans up)
  norm_num at this
end
theorem anyShift : AnyShift := by
  refine ⟨fun s hs Γ hΓ c hc => ?_, ?_, fun k c => funext fun i => ?_⟩
  · have tilt := Premise.tilted hs hΓ Premise.still c hc
    have cap : (2 : ℝ) ^ (26.9 : ℝ) ≤ ((2 ^ 27 : ℤ) : ℝ) :=
      (Builds.two_le (b := (27 : ℕ)) (by norm_num)).trans_eq (by rw [Real.rpow_natCast]; norm_num)
    have small : |∑ i, autocorrelation c i * Γ i| ≤ 2 ^ 27 := by
      simp only [Premise.still, add_zero] at tilt
      exact_mod_cast tilt.trans cap
    have e : Graupel.logRatio 0 c s (Γ + far) = 2 ^ 34 - ∑ i, autocorrelation c i * Γ i := by
      simp [Graupel.logRatio, correlation, polyMul, part, far, mul_add, sum_add_distrib, Pi.single_apply,
        show autocorrelation c 0 = 1 from rfl, sub_eq_add_neg]
    rw [abs_le] at small
    exact not_fair (Plan.given_meets ⟨0, Plan.zero_passes⟩ hs) hc (by rw [e]; omega) (by rw [e]; omega)
  · unfold testedKey Common.given
    rw [dif_pos ⟨0, Plan.zero_passes.1, Plan.zero_passes.2⟩, PMF.support_filter]
    exact ⟨Plan.zero_passes.1, Plan.zero_passes.2⟩
  have z : challengeTimes c 0 = (0, 0) := by
    unfold challengeTimes
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> simp [scale, ringMul]
  rw [z]
  refine sum_eq_zero fun j _ => ?_
  refine Fin.addCases (m := 5) (n := 6) (motive := fun j => inUnits (0, 0) j i.2.2 = 0) (fun j => ?_) (fun j => ?_) j <;> simp [inUnits]
theorem unfair : Unfair := fun s hs Γ hΓ c hc =>
  ⟨fun g => fair_of (Plan.given_meets ⟨0, Plan.zero_passes⟩ hs) (nearCovered s _ (Phase.moved_near hΓ g) c hc),
    fun ⟨_, _, fair⟩ => anyShift.1 s hs Γ hΓ c hc _ (fun _ _ _ => rfl) fair⟩

/-! ## The table -/
attribute [local irreducible] rowsUnderSk rowsUnderOk
theorem rowAlone : RowAlone := fun i h => by
  have a (i) : keyRowSum i 0 = 0 := by funext a k; simp [keyRowSum, Rows.poly_zero, polyConj]
  have c (m) : RingSk.image m 0 = 0 := by simp [RingSk.image, partsValue]
  have l (p) : rowsUnderSk[i].limb 0 0 far p = 0 := by
    unfold Row.limb
    cases e : rowsUnderSk[i].kind <;> simp_all [Rows.elt_zero, Rows.elt_times]
  unfold payloadSk Row.payload
  simp only [l, mul_zero, List.map_const', List.sum_replicate, smul_zero, map_zero]
theorem holds : Holds := fun κ pass => by
  have e := Premise.payload_moved κ.sk 0 κ.s κ.Γ far
  rw [add_zero] at e
  unfold Short pushed at *
  dsimp only at pass ⊢
  rw [e, add_right_comm, show ((0, 0) : SkSecret) = 0 from rfl, add_sub_add_right_eq_sub]
  exact pass
open Graupel.Luck.Every (gamma_row limbs_eq decode abs_sub_le_add coef_le elt_scaled) in
theorem refused : Refused := fun κ d pass sk pass' => by
  let i : Fin rowsUnderSk.length := ⟨41, by unfold rowsUnderSk; decide +kernel⟩
  obtain ⟨v, hv, -, e⟩ := pass.1 i
  obtain ⟨v', hv', -, e'⟩ := ((Premise.short_moved κ d).1 pass').1 i
  rw [Pi.add_apply, e, sk, Pi.sub_apply] at e'
  have mem : rowsUnderSk[i] ∈ allRows := List.mem_of_mem_filter (p := (·.kind ≠ .switch))
    (by have := List.getElem_mem i.2; unfold rowsUnderSk at this ⊢; exact this)
  have limbs := limbs_eq mem (v := v) (v' := v') (x := 0) (s := 0) (γ := far) (x' := (0, d.seed)) (s' := 0) (γ' := d.gamma.1)
    (by rw [← e']; exact (sub_add_cancel ..).symm.trans (congrArg (· + _) (add_sub_assoc ..)))
  rw [show rowsUnderSk[i] = _ from gamma_row] at limbs mem
  simp only [Row.limb] at limbs
  have whole := (Two.Rows.eq_iff mem _ _).2 limbs
  rw [elt_scaled, elt_scaled, ← Rows.elt_add, ← Rows.elt_add, Rows.cut_elt_iff] at whole
  have := (whole 0 0).dvd
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, padded, add_sub_add_comm, ← mul_sub] at this
  have near := abs_le.1 (Search.coef_of_sq (by norm_num) d.gamma.2 0)
  have zero := decode (M := 2 ^ 35) this (abs_sub_le_add (coef_le (B := 42200) ((Premise.size_iff (by norm_num) _).1 hv') _ _)
    (coef_le (B := 42200) ((Premise.size_iff (by norm_num) _).1 hv) _ _)) (by simp [far, abs_le]; omega) (by decide +kernel)
    (by decide +kernel)
  simp [far] at zero
  omega
theorem followed : Followed := by
  refine ⟨_, fun _ => trivial, Search.searching_alike, Search.searching_wide, LE.le.trans' ((MeasureTheory.measure_union_le _ _).trans
    ((add_le_add Search.unusual Premise.dealt).trans ?_)) (MeasureTheory.measure_mono fun κ bad => ?_)⟩
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; exact ENNReal.ofReal_le_ofReal Search.tails
  by_contra no
  obtain ⟨good, pass⟩ := not_or.1 no
  replace good : Search.Usual κ := not_not.1 good
  refine bad (Search.searching_right (Search.secretsOf_eq (Search.brief good (holds κ (not_not.1 pass)) rfl rfl rfl rfl rfl
    fun k => ?_) good.binds))
  have a := abs_le.1 (good.gamma k)
  show |κ.Γ k + far k| ≤ _
  rw [abs_le, far, Pi.single_apply]
  split_ifs <;> omega
theorem claims : Claims := ⟨rowAlone, refused, holds, followed, unfair, anyShift⟩
end Graupel.Tamper.Long
