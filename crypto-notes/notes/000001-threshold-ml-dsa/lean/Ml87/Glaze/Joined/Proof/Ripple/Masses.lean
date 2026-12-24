import Ml87.Glaze.Joined.Proof.Ripple.Lines
import Ml87.Glaze.Joined.Proof.Ripple.Sums
-- A copy of `Glaze.Joined.Proof.Ripple.Masses` at the constants of ML-DSA-87.
/-! # The masses of one attempt as integrals -/
noncomputable section
namespace Glaze.Game.Joined.Rip
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real Glaze.Game.Prem
open Finset hiding image
open scoped ENNReal Matrix
variable {L : Line} {R : Rotation} {A : Mat} {x : Pair} {κ : Fin 128 → ℤ} {c : Chal} {P : Signs}

/-- Word and shifts of a twist, in the form that the real draws read. -/
def plain (w : Twist R) : Game.Twist R := { word := w.1.word, coins := 0, shift := w.2.1, shift' := w.2.2 }
def entryOf (κ : Fin 128 → ℤ) (j : ZMod 32 × ZMod 32) (z : Vec 257 × ℝ) : Entry := ⟨κ, fun t => round (2 ^ 12 * z.1 t), 1, j.1, j.2⟩
/-- Direction, indices and radius are those of one real draw. -/
theorem mean_front (w : Twist R) {K : Entry → ℤ → Measure (Vec 257) → ℝ≥0∞} {G : Entry → ℤ → Vec 257 → ℝ≥0∞}
    (hG : ∀ e r, Measurable (G e r)) (hK : ∀ e r ν, IsProbabilityMeasure ν → K e r ν = ∫⁻ g, G e r g ∂ν) :
    mean (listed κ) (fun p => mean (radius p w) fun r => K p.1 r.1 r.2) =
    mean (Common.unif (ZMod 32 × ZMod 32)) fun j => ∫⁻ z, G (entryOf κ j z) (radiusOf z) (latentOf (plain w) z) ∂source (plain w) j := by
  haveI : IsProbabilityMeasure (sphereLaw 257) := sphereLaw_prob (by norm_num)
  rw [listed, mean_unif_prod]
  simp only [mean_bind', mean_pure', radius, mean_map]
  rw [mean_comm]
  refine congrArg _ (funext fun j => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun j' => ?_)
  haveI := within_prob (shell_lt (j + w.2.1) (j' + w.2.2))
  have m (a : Fin 257 → ℤ) : Measurable fun z : Vec 257 × ℝ => G ⟨κ, a, 1, j, j'⟩ (radiusOf z) (latentOf (plain w) z) :=
    measurable_at (φ := fun r z => G ⟨κ, a, 1, j, j'⟩ r (latentOf (plain w) z)) measurable_radiusOf fun r => (hG _ r).comp (measurable_latentOf _)
  have m' := measurable_at (φ := fun a z => G ⟨κ, a, 1, j, j'⟩ (radiusOf z) (latentOf (plain w) z)) (measurable_direction.comp measurable_fst) m
  rw [mean_look_pure _ measurable_direction (fun a => (m a).lintegral_prod_right' (ν := within (shell (j + w.2.1) (j' + w.2.2))))
    fun a ν _ => (mean_radius (plain w) (ν.prod (within (shell (j + w.2.1) (j' + w.2.2)))) (hG _) (hK _)).trans
      (lintegral_prod _ (m a).aemeasurable)]
  exact (lintegral_prod _ m'.aemeasurable).symm
theorem measurable_wscore (t : ℝ) (P : Signs) : Measurable (wscore t P) := by unfold wscore Party.padded; fun_prop
theorem measurable_dithered_wscore (t : ℝ) (P : Signs) (n : ℤ) : Measurable fun g => dithered (wscore t P g) n :=
  (measurable_dithered n).comp (measurable_wscore t P)
theorem mean_scored (ν : Measure (Vec 257)) [IsProbabilityMeasure ν] (H : ℤ → ℝ≥0∞) :
    mean (scored L x κ ν c) H = ∫⁻ g, mean (dithered (wscore L.t (partyAt L x κ c) g)) H ∂ν :=
  mean_mix ν (measurable_dithered_wscore _ _) H
theorem measurable_nonce (s : Signer L A P) (y : Coef) : Measurable fun g : Vec 257 => nonceLaw (images A) P (√(1 + L.t) • g) y :=
  (measurable_nonceLaw s.honest.2.1 s.honest.2.2 (by norm_num) y).comp (by fun_prop)
/-- All discrete values of one honest attempt: entry, radius, nonce and score. -/
def drawn (L : Line) (A : Mat) (x : Pair) (κ : Fin 128 → ℤ) (w : Twist R) (c : Chal) : PMF (Entry × ℤ × Pair × ℤ) := do
  let p ← listed κ; let r ← committed L A x p w; let n ← scored L x p.1.κ r.1.2 c
  pure (p.1, r.1.1, r.2, n)
/-- The discrete values of an honest attempt are those of one real draw. -/
theorem mean_drawn (s : Signer L A (partyAt L x κ c)) (w : Twist R) (F : Entry × ℤ × Pair × ℤ → ℝ≥0∞) :
    mean (drawn L A x κ w c) F = mean (Common.unif (ZMod 32 × ZMod 32)) fun j => ∫⁻ z,
      mean (nonceLaw (images A) (partyAt L x κ c) (√(1 + L.t) • latentOf (plain w) z)) (fun y =>
        mean (dithered (wscore L.t (partyAt L x κ c) (latentOf (plain w) z))) fun n => F (entryOf κ j z, radiusOf z, parts y, n)) ∂source (plain w) j := by
  have hN := measurable_nonce s
  have hD (H : ℤ → ℝ≥0∞) : Measurable fun g => mean (dithered (wscore L.t (partyAt L x κ c) g)) H :=
    measurable_mean (measurable_dithered_wscore _ _) fun _ => measurable_const
  rw [← mean_front (κ := κ) w (K := fun e r ν => mean (look ν fun g => nonceLaw (images A) (partyAt L x κ c) (√(1 + L.t) • g)) fun y =>
      mean (scored L x κ y.2 c) fun n => F (e, r, parts y.1, n))
    (G := fun e r g => mean (nonceLaw (images A) (partyAt L x κ c) (√(1 + L.t) • g)) fun y => mean (dithered (wscore L.t (partyAt L x κ c) g))
      fun n => F (e, r, parts y, n)) (fun e r => measurable_mean hN fun y => hD _) fun e r ν _ => by
    rw [mean_congr _ fun y hy => @mean_scored L x κ c y.2 (look_prob ν hN y hy) _, mean_look_lintegral ν hN
      (φ := fun y g => mean (dithered (wscore L.t (partyAt L x κ c) g)) fun n => F (e, r, parts y, n)) fun y => hD _]]
  simp only [drawn, listed, committed, mean_bind', mean_pure']
  rfl
/-- An entry of the list holds the `κ` that was given. -/
theorem with_kappa {β : Type} (f : (Fin 128 → ℤ) → Entry × Measure (Vec 257) → PMF β) : (listed κ >>= f κ) = listed κ >>= fun p => f p.1.κ p := by
  simp only [listed, bind_assoc, pure_bind]
theorem attempt_eq (w : Twist R) : attempt L A x κ w c = (drawn L A x κ w c).map (·.2.2) := by
  simp only [drawn, ← PMF.monad_map_eq_map, map_bind, map_pure]
  exact with_kappa fun κ' p => do let d ← committed L A x p w; pure (d.2, ← scored L x κ' d.1.2 c)
/-- Nonce and score. -/
theorem attempt_apply (s : Signer L A (partyAt L x κ c)) (w : Twist R) (y : Coef) (n : ℤ) :
    attempt L A x κ w c (parts y, n) = massOf L.t A (partyAt L x κ c) (spherical shells) y n := by
  have e (y' : Coef) (n' : ℤ) : ind ((parts y', n') = (parts y, n)) = ind (y' = y) * ind (n' = n) := by
    rw [← ind_and]
    exact ind_congr (Prod.ext_iff.trans (and_congr_left' (partsEquiv ℤ).injective.eq_iff))
  rw [attempt_eq, ← mean_ind_eq, mean_map, mean_drawn s, massOf,
    ← mean_source (plain w) (G := fun g => nonceLaw (images A) (partyAt L x κ c) (√(1 + L.t) • g) y * dithered (wscore L.t (partyAt L x κ c) g) n)
      ((measurable_nonce s y).mul (measurable_dithered_wscore _ _ n))]
  simp only [e, mean_mul, mean_mul_const, mean_ind_eq]
theorem tsum_massOf (s : Signer L A P) (μ : Measure (Vec 257)) (y : Coef) : ∑' n, massOf L.t A P μ y n = nonceMass L.t A P μ y := by
  simp only [massOf, nonceMass]
  rw [← lintegral_tsum fun n => ((measurable_nonce s y).fun_mul (measurable_dithered_wscore L.t P n)).aemeasurable]
  simp only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
attribute [local irreducible] images
theorem massOf_zero (s : Signer L A P) (μ : Measure (Vec 257)) {y : Coef} (hy : ¬ Inside (image A (parts y))) (n : ℤ) : massOf L.t A P μ y n = 0 := by
  have z (g) := nonceLaw_zero s.honest.2.1 s.honest.2.2 (by norm_num) g (y := y) fun c => hy (images_image A y ▸ (mem_good A _).1 c)
  simp only [massOf, z, zero_mul, lintegral_zero]
theorem massOf_le {ν ν' : Measure ℝ} [SFinite ν] [SFinite ν'] {k : ℝ≥0∞} (l : ν ≤ k • ν') (y : Coef) (n : ℤ) :
    massOf L.t A P (spherical ν) y n ≤ k * massOf L.t A P (spherical ν') y n :=
  (lintegral_mono' (spherical_le l) le_rfl).trans_eq (by rw [lintegral_smul_measure, smul_eq_mul]; rfl)
theorem massOf_shells (y : Coef) (n : ℤ) :
    massOf L.t A P (spherical shells) y n ≤ massOf L.t A P (spherical (chiLaw 257)) y n + massOf L.t A P (spherical extra) y n := by
  rw [shells_eq, spherical_add, massOf, lintegral_add_measure]
  exact add_le_add_left ((massOf_le (k := 1) (by rw [one_smul]; exact inner_le) y n).trans_eq (one_mul _)) _
theorem ae_norm_sphere : ∀ᵐ u ∂sphereLaw 257, ‖u‖ = 1 := by
  refine Measure.ae_smul_measure ((ae_map_iff measurable_subtype_coe.aemeasurable ?_).2 (.of_forall fun u => by simpa using u.2)) _
  exact (measurableSet_singleton (1 : ℝ)).preimage measurable_norm
/-- The widened score of a spherical latent reads `B` and `t` alone. -/
theorem lintegral_wscore (t0 : 0 ≤ L.t) (h : ‖P.kc‖ ≤ P.len) (len : P.len = L.B / √(1 + L.t)) (ν : Measure ℝ) [SFinite ν] {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ g, ψ (wscore L.t P g) ∂spherical ν = ∫⁻ p, ψ (L.Ct - p.1 * L.B * p.2 0 - L.t * p.1 ^ 2 / 2) ∂ν.prod (sphereLaw 257) := by
  have B0 := (norm_nonneg _).trans h
  have k : ‖-P.key‖ = P.len := by rw [norm_neg, norm_key P h]
  have r0 : 0 < √(1 + L.t) := sqrt_pos.2 (by linarith)
  rw [lintegral_spherical _ (G := fun g => ψ (wscore L.t P g)) (hψ.comp (measurable_wscore _ _)), lintegral_prod _ (Measurable.aemeasurable (by fun_prop))]
  refine lintegral_congr fun r => ?_
  have m : Measurable fun t : ℝ => ψ (L.Ct - r * √(1 + L.t) * t - L.t * r ^ 2 / 2) := by fun_prop
  have e := congrArg (∫⁻ t, ψ (L.Ct - r * √(1 + L.t) * t - L.t * r ^ 2 / 2) ∂·) (sphereLaw_map_inner 256 _ _ k B0)
  rw [projLaw, lintegral_map m (by fun_prop), lintegral_map m (by fun_prop)] at e
  refine (lintegral_congr_ae (ae_norm_sphere.mono fun u hu => congrArg ψ ?_)).trans (e.trans (lintegral_congr fun u => congrArg ψ ?_))
  · simp only [wscore, Party.padded, inner_neg_left, neg_neg, real_inner_smul_right, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, len, Line.Ct, div_pow,
      sq_sqrt (show 0 ≤ 1 + L.t by linarith)]
    field_simp; ring
  · rw [len]; field_simp
/-- The sum over a coset frees the score from the nonce, in both orders. -/
theorem massOf_coset (hL : L ∈ lines) (s : Signer L A P) (ν : Measure ℝ) [SFinite ν] (t : Common.Vec 8 Fq) (n : ℤ) : Within (.ofReal es)
    (∑' y, if image A (parts y) = t then massOf L.t A P (spherical ν) y n else 0) (inside t * freeMass L ν n) := by
  have hN := measurable_nonce s
  have e : (∑' y, if image A (parts y) = t then massOf L.t A P (spherical ν) y n else 0) =
      ∫⁻ g, mean (nonceLaw (images A) P (√(1 + L.t) • g)) (fun y => ind (image A (parts y) = t)) * dithered (wscore L.t P g) n ∂spherical ν := by
    simp only [mean, ← ENNReal.tsum_mul_right]
    refine (tsum_congr fun y => ?_).trans (lintegral_tsum fun y =>
      (((hN y).mul_const (ind (image A (parts y) = t))).fun_mul (measurable_dithered_wscore _ P n)).aemeasurable).symm
    by_cases c : image A (parts y) = t
    · simp only [if_pos c, ind_pos c, mul_one, massOf]
    · simp only [if_neg c, ind_neg c, mul_zero, zero_mul, lintegral_zero]
  rw [e, freeMass, ← lintegral_wscore (by linarith [(lineFacts hL).t.1]) s.honest.1.2.2.1 s.len ν (measurable_dithered n), Within, ← mul_assoc,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)),
    ← lintegral_const_mul' _ _ (PMF.apply_ne_top _ _), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor <;> refine lintegral_mono fun g => ?_
  · exact mul_le_mul_left (image_within s.honest _ t).1 _
  · exact (mul_le_mul_left (image_within s.honest _ t).2 _).trans_eq (mul_assoc ..)
/-- The chance of a failed proof, given the twist. -/
def failGiven (L : Line) (κ : Fin 128 → ℤ) (w : Twist R) (c : Chal) : ℝ≥0∞ := mean (Common.unif (ZMod 32 × ZMod 32)) fun j => ∫⁻ z,
  mean (dithered (wscore L.t (partyAt L 0 κ c) (latentOf (plain w) z))) (fun n => ind ¬ (entryOf κ j z).Proves L w c (radiusOf z) n) ∂source (plain w) j
theorem failure_eq (L : Line) (R : Rotation) (κ : Fin 128 → ℤ) (c : Chal) : failure L R κ c True = mean (twisting R) fun w => failGiven L κ w c := by
  rw [← mean_ind_true, failure, mean_bind']
  refine congrArg _ (funext fun w => ?_)
  rw [failGiven, ← mean_front (κ := κ) w (K := fun e r ν => mean (scored L 0 κ ν c) fun n => ind ¬ e.Proves L w c r n)
    (G := fun e r g => mean (dithered (wscore L.t (partyAt L 0 κ c) g)) fun n => ind ¬ e.Proves L w c r n)
    (fun e r => measurable_mean (measurable_dithered_wscore _ _) fun _ => measurable_const) fun e r ν _ => mean_scored ν _]
  simp only [mean_bind', mean_pure']
/-- Image and failure. -/
theorem drawn_fail (s : Signer L A (partyAt L x κ c)) (w : Twist R) (t : Common.Vec 8 Fq) :
    mean (drawn L A x κ w c) (fun d => ind (image A d.2.2.1 = t ∧ ¬ d.1.Proves L w c d.2.1 d.2.2.2)) ≤ .ofReal es * inside t * failGiven L κ w c := by
  rw [mean_drawn s, failGiven, ← mean_mul]
  refine mean_mono _ fun j _ => ?_
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _))]
  refine lintegral_mono fun z => ?_
  simp only [ind_and, mean_mul, mean_mul_const]
  exact mul_le_mul_left (image_within s.honest _ t).1 _
theorem keyFree : KeyFree := by
  intro L h R A x κ w c e p f
  have s := signer h e p f
  haveI := shells_prob
  haveI : IsProbabilityMeasure (sphereLaw 257) := sphereLaw_prob (by norm_num)
  ext n
  rw [freeScore_fst, freeMass, ← lintegral_wscore (by linarith [(lineFacts h).t.1]) s.honest.1.2.2.1 s.len shells (measurable_dithered n), attempt_eq,
    ← mean_ind_eq, mean_map, mean_map, mean_drawn s, ← mean_source (plain w) (measurable_dithered_wscore _ _ n)]
  simp only [mean_ind_eq, mean_const]

end Glaze.Game.Joined.Rip
