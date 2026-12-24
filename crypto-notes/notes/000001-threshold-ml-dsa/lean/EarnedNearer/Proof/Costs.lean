import EarnedNearer.Proof.Defs
import RimeCapped.Proof.Prices.Costs
/-! # The costs do not fall as the shift grows -/
noncomputable section
namespace EarnedNearer
open Classical Finset MeasureTheory ProbabilityTheory Real Common RimeCapped
open Smoothing (epsM dualVar red)
open Subgaussian (pi)
open scoped ENNReal Matrix
open Rime.Lemmas.Renyi
variable {κ : Choice} {h0 M : ℝ} {g t : ℕ}

/-- The mean of the positive part of c + b n, for a standard normal n. -/
def ramp (b c : ℝ) : ℝ := ∫ n, max (c + b * n) 0 ∂gaussianReal 0 1

theorem integrable_line (b c : ℝ) : Integrable (fun n => c + b * n) (gaussianReal 0 1) :=
  (integrable_const c).add (Resp.integrable_id_std.const_mul b)
theorem integrable_ramp (b c : ℝ) : Integrable (fun n => max (c + b * n) 0) (gaussianReal 0 1) := (integrable_line b c).pos_part
theorem ramp_nonneg (b c : ℝ) : 0 ≤ ramp b c := integral_nonneg fun _ => le_max_right _ _
theorem ofReal_ramp (b c : ℝ) : ENNReal.ofReal (ramp b c) = ∫⁻ n, .ofReal (max (c + b * n) 0) ∂gaussianReal 0 1 :=
  ofReal_integral_eq_lintegral_ofReal (integrable_ramp b c) (ae_of_all _ fun _ => le_max_right _ _)
theorem ramp_mono (b : ℝ) : Monotone (ramp b) := fun _ _ h =>
  integral_mono (integrable_ramp _ _) (integrable_ramp _ _) fun _ => max_le_max_right 0 (add_le_add h le_rfl)
theorem ramp_convex (b : ℝ) : ConvexOn ℝ Set.univ (ramp b) := ⟨convex_univ, fun x _ y _ s r s0 r0 sr => by
  simp only [smul_eq_mul, ramp]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_ramp b x).const_mul s) ((integrable_ramp b y).const_mul r)]
  refine integral_mono (integrable_ramp _ _) (((integrable_ramp b x).const_mul s).add ((integrable_ramp b y).const_mul r)) fun n => ?_
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (x + b * n) 0) s0
  have h2 := mul_le_mul_of_nonneg_left (le_max_left (y + b * n) 0) r0
  have h3 := mul_nonneg s0 (le_max_right (x + b * n) 0)
  have h4 := mul_nonneg r0 (le_max_right (y + b * n) 0)
  have e : s * x + r * y + b * n = s * (x + b * n) + r * (y + b * n) := by linear_combination (-(b * n)) * sr
  exact max_le (by linarith) (by linarith)⟩
theorem ramp_le (b c : ℝ) : ramp b c ≤ |c| + ramp b 0 := by
  have i : Integrable (fun n => |c| + max (0 + b * n) 0) (gaussianReal 0 1) := (integrable_const _).add (integrable_ramp b 0)
  refine (integral_mono (integrable_ramp b c) i fun n => ?_).trans_eq ?_
  · exact max_le (add_le_add (le_abs_self c) (by rw [zero_add]; exact le_max_left _ _))
      (add_nonneg (abs_nonneg c) (le_max_right _ _))
  · rw [integral_add (integrable_const _) (integrable_ramp b 0), integral_const, probReal_univ, one_smul, ramp]
/-- A wider centred normal value is larger in the convex order. -/
theorem widen {H : ℝ → ℝ} (hH : ConvexOn ℝ Set.univ H) (H0 : ∀ y, 0 ≤ H y) (hm : Monotone H) {b b' c c' : ℝ} (b0 : 0 ≤ b)
    (hb : b ≤ b') (hc : c ≤ c') : ∫⁻ x, ENNReal.ofReal (H (c + b * x)) ∂gaussianReal 0 1 ≤
      ∫⁻ x, ENNReal.ofReal (H (c' + b' * x)) ∂gaussianReal 0 1 := by
  rcases hb.eq_or_lt with rfl | hb
  · exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hm (add_le_add hc le_rfl))
  simpa only [NNReal.coe_one, div_one] using Resp.gauss_convex_mono hH H0 hm 1 b0 hb.le (b0.trans_lt hb) hc
theorem ramp_widen {b b' : ℝ} (b0 : 0 ≤ b) (hb : b ≤ b') (c : ℝ) : ramp b c ≤ ramp b' c := by
  rw [← ENNReal.ofReal_le_ofReal_iff (ramp_nonneg _ _), ofReal_ramp, ofReal_ramp]
  exact widen ramp_max.convex ramp_max.nonneg ramp_max.mono b0 hb le_rfl
theorem pairL_eq (c b b' : ℝ) : pairL c b b' = ∫⁻ x, .ofReal (ramp b' (c + b * x) ^ 2) ∂gaussianReal 0 1 :=
  lintegral_congr fun x => by rw [ENNReal.ofReal_pow (ramp_nonneg _ _), ofReal_ramp]

/-- Wider centred normal values are larger in the convex order. -/
theorem pairL_mono {c c' b₁ b₂ b₁' b₂' : ℝ} (hc : c ≤ c') (h1 : 0 ≤ b₁) (h2 : 0 ≤ b₂) (l1 : b₁ ≤ b₁') (l2 : b₂ ≤ b₂') :
    pairL c b₁ b₂ ≤ pairL c' b₁' b₂' := by
  rw [pairL_eq, pairL_eq]
  refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (ramp_nonneg _ _) (ramp_widen h2 l2 _) 2)).trans ?_
  exact widen (H := fun y => ramp b₂' y ^ 2) ((ramp_convex b₂').pow (fun y _ => ramp_nonneg _ y) 2) (fun _ => sq_nonneg _)
    (fun _ _ h => pow_le_pow_left₀ (ramp_nonneg _ _) (ramp_mono _ h) 2) h1 l1 hc
theorem integrable_ramp_sq (c b b' : ℝ) : Integrable (fun x => ramp b' (c + b * x) ^ 2) (gaussianReal 0 1) := by
  have l : MemLp (fun x : ℝ => c + b * x) 2 (gaussianReal 0 1) :=
    (memLp_const c).add ((memLp_id_gaussianReal 2).const_mul b)
  have l' : MemLp (fun x : ℝ => |c + b * x| + ramp b' 0) 2 (gaussianReal 0 1) := l.abs.add (memLp_const _)
  have m : Measurable fun x : ℝ => ramp b' (c + b * x) ^ 2 := ((ramp_mono b').measurable.comp (by fun_prop)).pow_const 2
  refine l'.integrable_sq.mono' m.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (ramp_nonneg _ _) (ramp_le _ _) 2
theorem pairMean_nonneg (κ : Choice) (M : ℝ) (t : ℕ) (ν : ℝ) : 0 ≤ pairMean κ M t ν := integral_nonneg fun _ => sq_nonneg _
theorem pairMean_eq (κ : Choice) (M : ℝ) (t : ℕ) (ν : ℝ) : pairMean κ M t ν = ∫ u, ramp (ν * √(1 - 1 / t) / √(1 - κ.ζ'))
    (ν ^ 2 / 2 - log M + ν * √(1 / t) / √(1 - κ.ζ') * u) ^ 2 ∂gaussianReal 0 1 := by
  unfold pairMean ramp Choice.wide
  congr 1 with u
  congr 2 with z
  congr 1
  ring
theorem ofReal_pairMean (κ : Choice) (M : ℝ) (t : ℕ) (ν : ℝ) : ENNReal.ofReal (pairMean κ M t ν) =
    pairL (ν ^ 2 / 2 - log M) (ν * √(1 / t) / √(1 - κ.ζ')) (ν * √(1 - 1 / t) / √(1 - κ.ζ')) := by
  rw [pairMean_eq, pairL_eq]
  exact ofReal_integral_eq_lintegral_ofReal (integrable_ramp_sq _ _ _) (ae_of_all _ fun _ => sq_nonneg _)
theorem pairMean_mono (κ : Choice) (M : ℝ) (t : ℕ) {ν ν' : ℝ} (h0 : 0 ≤ ν) (l : ν ≤ ν') : pairMean κ M t ν ≤ pairMean κ M t ν' := by
  rw [← ENNReal.ofReal_le_ofReal_iff (pairMean_nonneg _ _ _ _), ofReal_pairMean, ofReal_pairMean]
  exact pairL_mono (by gcongr) (by positivity) (by positivity) (by gcongr) (by gcongr)

theorem Fit.eps_lt_one (F : Fit κ h0 M g t) : κ.ε < 1 := F.smoothing.2.1.2.trans_lt (by norm_num)
theorem Fit.one_le_e1 (F : Fit κ h0 M g t) : 1 + 2 * κ.ε ≤ κ.e1 := by
  have := F.eps_lt_one; have := F.smoothing.2.1.1
  rw [Choice.e1, le_div_iff₀ (by linarith)]; nlinarith
theorem eps_le_narrow (h1 : 0 < κ.ζ) (h2 : κ.ζ < 1) (e0 : 0 ≤ κ.ε) (z0 : 0 < κ.ζ') (z1 : κ.ζ' < 1) : κ.ε ≤ κ.narrow := by
  have r : √κ.ζ' ≤ 1 := sqrt_le_one.2 z1.le
  have p : 0 < 1 - κ.ζ := sub_pos.2 h2
  rw [Choice.narrow, le_div_iff₀ (sqrt_pos.2 z0)]
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (r.trans (one_le_exp (by positivity))) e0) (by positivity)
theorem Fit.e1_le_en (F : Fit κ h0 M g t) : κ.e1 ≤ κ.en := by
  obtain ⟨⟨h1, h2⟩, ⟨e0, -⟩, ⟨z0, z1⟩, -⟩ := F.smoothing
  exact div_le_div_of_nonneg_right (add_le_add le_rfl (eps_le_narrow h1 (by linarith) e0 z0 z1)) (sub_pos.2 F.eps_lt_one).le
theorem Fit.e1_le_enHalf (F : Fit κ h0 M g t) : κ.e1 ≤ enHalf κ h0 := by
  obtain ⟨⟨h1, h2⟩, ⟨e0, -⟩, ⟨z0, z1⟩, -⟩ := F.smoothing
  exact div_le_div_of_nonneg_right (add_le_add le_rfl (eps_le_narrow (κ := { κ with ζ := 2 * κ.ζ, g0 := h0 })
    (mul_pos two_pos h1) h2 e0 z0 z1)) (sub_pos.2 F.eps_lt_one).le
theorem Fit.e1_ge (F : Fit κ h0 M g t) : 1 ≤ κ.e1 := by linarith [F.one_le_e1, F.smoothing.2.1.1]
theorem Fit.clip_nonneg (F : Fit κ h0 M g t) (ν : ℝ) : 0 ≤ κ.clip M ν := by
  obtain ⟨hM, -, d0⟩ := F.orders
  have := ramp_max.meanOf_nonneg κ M ν; have := F.e1_ge.trans F.e1_le_en
  rw [clip_eq]; positivity
theorem Fit.clip_mono (F : Fit κ h0 M g t) {ν ν' : ℝ} (ν0 : 0 ≤ ν) (l : ν ≤ ν') : κ.clip M ν ≤ κ.clip M ν' :=
  mul_le_mul_of_nonneg_left (add_le_add (ramp_max.meanOf_mono F.smoothing.2.2.1.2 _ ν0 l) le_rfl)
    (zero_le_one.trans (F.e1_ge.trans F.e1_le_en))
theorem Fit.first_nonneg (F : Fit κ h0 M g t) {ν : ℝ} (c : κ.clip M ν ≤ 1 / 2) : 0 ≤ first κ M ν :=
  mul_nonneg_of_nonpos_of_nonpos (by linarith [F.orders.2.1]) (log_nonpos (by linarith) (by linarith [F.clip_nonneg ν]))
theorem Fit.norm2_nonneg (F : Fit κ h0 M g t) (ν : ℝ) : 0 ≤ norm2 κ h0 M t ν := by
  obtain ⟨hM, -, d0⟩ := F.orders
  have := F.e1_ge; have := F.e1_ge.trans F.e1_le_enHalf
  unfold norm2; positivity

theorem Fit.gamma_rises (F : Fit κ h0 M g t) {ν ν' : ℝ} (ν0 : 0 ≤ ν) (l : ν ≤ ν') (c' : κ.clip M ν' ≤ 1 / 2) :
    0 ≤ gamma κ h0 M g t ν ∧ gamma κ h0 M g t ν ≤ gamma κ h0 M g t ν' := by
  obtain ⟨hM, ha, d0⟩ := F.orders
  have cl := F.clip_mono ν0 l
  have f0 := F.first_nonneg (cl.trans c')
  have fl : first κ M ν ≤ first κ M ν' :=
    mul_le_mul_of_nonpos_left (log_le_log (by linarith) (by linarith)) (by linarith)
  have n0 := F.norm2_nonneg ν
  have nl : norm2 κ h0 M t ν ≤ norm2 κ h0 M t ν' := by
    have := F.e1_ge; have := F.e1_ge.trans F.e1_le_enHalf; have := pairMean_mono κ M t ν0 l
    unfold norm2; gcongr
  have gl : (g : ℝ) * first κ M ν ≤ g * first κ M ν' := by gcongr
  unfold gamma
  refine ⟨by split_ifs; exacts [le_min f0 (by positivity), f0], ?_⟩
  split_ifs with a b b
  · exact min_le_min fl (by gcongr)
  · exact (min_le_left _ _).trans fl
  · exact absurd (gl.trans b) a
  · exact fl
theorem Fit.release_rises (F : Fit κ h0 M g t) {ν ν' : ℝ} (ν0 : 0 ≤ ν) (l : ν ≤ ν') (c' : κ.clip M ν' ≤ 1 / 2) :
    0 ≤ κ.releaseCost M ν ∧ κ.releaseCost M ν ≤ κ.releaseCost M ν' := by
  have a0 : 0 ≤ κ.a := zero_le_two.trans F.orders.2.1
  have := (ramp_clipped a0).meanOf_nonneg κ M ν; have := F.e1_ge.trans F.e1_le_en; have := F.orders.1
  have := (ramp_clipped a0).meanOf_mono F.smoothing.2.2.1.2 M ν0 l; have cl := F.clip_mono ν0 l
  rw [releaseCost_eq, releaseCost_eq]
  exact ⟨le_min (by positivity) (F.first_nonneg (cl.trans c')),
    min_le_min (by gcongr) (mul_le_mul_of_nonpos_left (log_le_log (by linarith) (by linarith)) (neg_nonpos.2 a0))⟩
theorem rises : Rises := by
  intro κ h0 M g t F ν ν' ν0 l c'
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨⟨F.clip_nonneg ν, F.clip_mono ν0 l⟩, F.gamma_rises ν0 l c', F.release_rises ν0 l c'⟩
end EarnedNearer
