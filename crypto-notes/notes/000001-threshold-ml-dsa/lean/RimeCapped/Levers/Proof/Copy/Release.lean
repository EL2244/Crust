import RimeCapped.Proof.Copy.Noised
import RimeCapped.Proof.Copy.Tilt
import RimeCapped.Levers.Proof.Copy.Worth
/-! # Completing the square at a release, in one part -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function MeasureTheory ProbabilityTheory Matrix Common Levers.Row
open Flurry.Bridged (app)
open scoped ENNReal MatrixOrder
variable {ρ : Row} {n : ℕ} {X : Part ρ n} {c : Challenge}

theorem Part.measurable_weight (X : Part ρ n) (c : Challenge) (φ w : Vec n ℝ) (z : Vec n ℤ) {Y : Type} [MeasurableSpace Y]
    {f g : Y → Vec n ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun y => ENNReal.ofReal (∏ i, dens (w i) (z i - X.centre c φ (f y) (g y) i)) :=
  ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => (measurable_dens _).comp
    (((measurable_pi_apply i).comp (X.measurable_centre c φ hf hg)).const_sub _))
/-- The mean over the tape of the weight of z around the centre, as a mean over a normal law. -/
theorem Part.lintegral_centre (X : Part ρ n) (c : Challenge) (φ w W : Vec n ℝ) (z : Vec n ℤ) (a : ℝ≥0∞) :
    ∫⁻ ω, .ofReal (∏ i, dens (w i) (z i - X.centre c φ W ω i)) * a ∂normal n 1 =
      ∫⁻ y, .ofReal (∏ i, dens (w i) (z i + scale c φ i - y i)) * a ∂Gauss.N (WithLp.toLp 2 ((X.υ / X.p) • scale c W))
        (X.D • 1 - (X.υ ^ 2 / X.p) • (times n c * (times n c)ᵀ)) := by
  rw [← lintegral_normal _ _ (F := fun y => .ofReal (∏ i, dens (w i) (z i + scale c φ i - y i)) * a)
    ((ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => (measurable_dens _).comp (by fun_prop))).mul_const _)]
  refine lintegral_congr fun ω => ?_
  congr 2
  refine prod_congr rfl fun i _ => congrArg _ ?_
  simp only [Part.centre, Pi.add_apply, Pi.sub_apply]
  ring

/-- A part that leaks nothing. -/
theorem Part.release_idle (hX : X.Fine) (h : X.υ = 0) (I : ρ.Places) (φ W : Vec n ℝ) (z : Vec n ℤ) (a : ℝ≥0∞) :
    ∫⁻ ω, .ofReal (∏ i, dens (X.var I i - X.D) (z i - X.centre c φ W ω i)) * a ∂normal n 1 =
      .ofReal (∏ i, dens (X.var I i) (z i + scale c φ i)) * a := by
  rcases hX.spare.eq_or_lt with d | d
  · simp [Part.centre, h, ← d]
  rw [X.lintegral_centre, h, zero_pow two_ne_zero, zero_div, zero_smul, zero_smul, sub_zero, smul_one_eq_diagonal,
    tilt d (hX.wide I) _ (fun i => z i + scale c φ i) measurable_const]
  simp

/-- The density of z around the centre of an armed attempt, joined with the vector of its slot, is the density around the known centre times
the law of what is left of the slot. -/
theorem Part.release_law {X : Part ρ n} (hX : X.Fine) {c : Challenge} (hc : Peak ρ.P c) (I : ρ.Places) (x φ : Vec n ℝ) (z : Vec n ℤ)
    {G : Vec n ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, ∫⁻ ω', .ofReal (∏ i, dens (X.var I i - X.D) (z i - X.centre c φ (noised (X.p • 1) x ω) ω' i)) *
      G (noised (X.p • 1) x ω - X.used I c φ z) ∂normal n 1 ∂normal n 1 =
    .ofReal (∏ i, dens (X.var I i) (z i - (X.υ • scale c x - scale c φ) i)) *
      ∫⁻ ω, G (noised (X.p • 1 - X.charge I c) x ω) ∂normal n 1 := by
  by_cases h : X.υ = 0
  · have p : X.p = 0 := by rw [hX.reserve, h]; simp
    simp only [Part.release_idle hX h]
    simp [h, p, noised, Part.used, Part.charge]
  have d : 0 < X.D := hX.spare.lt_of_ne fun e => h (hX.idle e.symm)
  have p : 0 < X.p := by have := hX.peak; rw [hX.reserve]; positivity
  have inv : (X.p • (1 : Square n))⁻¹ = X.p⁻¹ • 1 :=
    Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, inv_mul_cancel₀ p.ne', mul_one, one_smul])
  have rest : (X.p • 1 - (X.υ • times n c)ᵀ * diagonal (fun _ => X.D)⁻¹ * (X.υ • times n c)).PosSemidef := by
    convert (hc.psd (n := n)).smul (show 0 ≤ X.υ ^ 2 / X.D by positivity) using 1
    rw [show (diagonal (fun _ => X.D)⁻¹ : Square n) = X.D⁻¹ • 1 from (smul_one_eq_diagonal _).symm, smul_sub, smul_smul, hX.reserve,
      transpose_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul, smul_smul, smul_smul]
    congr 2 <;> ring
  have key := seen (PosDef.one.smul p) (X.υ • times n c) d (hX.wide I) rest (WithLp.toLp 2 x)
    (WithLp.toLp 2 fun i => z i + scale c φ i) (G := fun V => G V.ofLp) (hG.comp (by fun_prop))
  have e1 : X.p • 1 - (X.υ • times n c)ᵀ * diagonal (X.var I)⁻¹ * (X.υ • times n c) = X.p • 1 - X.charge I c := by
    rw [Part.charge, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  have e2 : diagonal (fun _ => X.D) - X.υ • times n c * (X.p • 1)⁻¹ * (X.υ • times n c)ᵀ =
      X.D • 1 - (X.υ ^ 2 / X.p) • (times n c * (times n c)ᵀ) := by
    rw [inv, smul_one_eq_diagonal X.D, transpose_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.smul_mul, smul_smul, smul_smul]
    congr 2; ring
  have e3 (V : Gauss.E (Fin (n * 256))) :
      app (X.υ • times n c * (X.p • 1)⁻¹) V = WithLp.toLp 2 ((X.υ / X.p) • scale c V.ofLp) := by
    rw [inv, Matrix.mul_smul, Matrix.mul_one, smul_smul, app, smul_mulVec, times_mulVec, div_eq_inv_mul]
  have e4 : ((X.υ • times n c)ᵀ * diagonal (X.var I)⁻¹) *ᵥ (fun i => z i + scale c φ i) = X.used I c φ z := by
    rw [Part.used, transpose_smul, Matrix.smul_mul, smul_mulVec, ← mulVec_mulVec]
    congr 2
    funext i
    rw [mulVec_diagonal, Pi.inv_apply, div_eq_inv_mul]
  rw [e1, e2] at key
  rw [lintegral_noised _ x hG, lintegral_noised _ x (F := fun W => ∫⁻ ω', .ofReal (∏ i, dens (X.var I i - X.D)
    (z i - X.centre c φ W ω' i)) * G (W - X.used I c φ z) ∂normal n 1) ((X.measurable_weight c φ _ z measurable_fst measurable_snd).mul
      (hG.comp (measurable_fst.sub_const _))).lintegral_prod_right']
  simp only [X.lintegral_centre c φ fun i => X.var I i - X.D]
  simp only [e3, WithLp.ofLp_sub, e4] at key
  refine key.trans ?_
  congr 2
  refine prod_congr rfl fun i _ => congrArg _ ?_
  simp only [smul_mulVec, times_mulVec, Pi.sub_apply]
  ring
end RimeCapped.Levers
