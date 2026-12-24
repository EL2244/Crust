import RimeCapped.Levers.Proof.Any.Copy.Ledger
/-! # Any T of N: splitting a slot off a pool of any precision, and a summed response, in one part -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function MeasureTheory ProbabilityTheory Matrix Common Levers.Row
open Flurry.Bridged (app)
open scoped ENNReal MatrixOrder
variable {ρ : Row} {n : ℕ} {X : Part ρ n} {c : Challenge}

/-- The pool that is left and the vector of the new slot are independent. -/
theorem Part.cut_law (hX : X.Fine) {B : Square n} (h : (B - X.p • 1).PosSemidef) (x : Vec n ℝ)
    {G : Vec n ℝ × Vec n ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ξ, ∫⁻ ω, G (noised B x ξ - X.cut B (noised B x ξ) ω, X.cut B (noised B x ξ) ω) ∂normal n 1 ∂normal n 1 =
    ∫⁻ ξ, ∫⁻ ω, G (noised (B - X.p • 1) x ξ, noised (X.p • 1) x ω) ∂normal n 1 ∂normal n 1 := by
  rcases hX.p_nonneg.eq_or_lt with z | z
  · simp [Part.cut, noised, ← z]
  have hB : B.PosDef := by
    simpa using (PosDef.one.smul z).add_posSemidef h
  have e1 : (X.p • (1 : Square n))ᵀ * diagonal (fun _ => X.p)⁻¹ = 1 := by
    rw [transpose_smul, transpose_one, smul_mul_assoc, Matrix.one_mul, ← diagonal_smul, ← diagonal_one]
    exact congrArg _ (funext fun _ => mul_inv_cancel₀ z.ne')
  have e2 : diagonal (fun _ => X.p) = X.p • (1 : Square n) := (smul_one_eq_diagonal _).symm
  have e3 : X.p • (1 : Square n) * B⁻¹ * (X.p • (1 : Square n))ᵀ = X.p ^ 2 • B⁻¹ := by
    rw [transpose_smul, transpose_one, smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one, smul_smul, sq]
  have st := Flurry.Bridged.step hB (X.p • 1) (v := fun _ => X.p) (fun _ => z) (by rwa [e1, Matrix.one_mul]) (WithLp.toLp 2 x)
    (F := fun v => G (v.2.ofLp, v.1.ofLp)) (hG.comp (by fun_prop))
  rw [e1, e2, e3, Matrix.one_mul, smul_mul_assoc, Matrix.one_mul] at st
  have m : Measurable fun v : Vec n ℝ × Vec n ℝ => G (v.1 - X.cut B v.1 v.2, X.cut B v.1 v.2) :=
    have := Any.measurable_cut X B (measurable_fst (α := Vec n ℝ)) measurable_snd
    hG.comp ((measurable_fst.sub this).prodMk this)
  have m' : Measurable fun v : Vec n ℝ × Gauss.E (Fin (n * 256)) => G (v.2.ofLp, v.1) := hG.comp (by fun_prop)
  have l := lintegral_noised B x (F := fun V => ∫⁻ ω, G (V - X.cut B V ω, X.cut B V ω) ∂normal n 1) m.lintegral_prod_right'
  have r₁ := swap_maps (normal n 1) (measurable_noised (B - X.p • 1) x) (measurable_noised (X.p • 1) x) hG
  have r₂ := lintegral_congr (μ := normal n 1) fun ω =>
    lintegral_noised (B - X.p • 1) x (F := fun V => G (V, noised (X.p • 1) x ω)) (hG.comp measurable_prodMk_right)
  have r₃ := lintegral_noised (X.p • 1) x (F := fun u => ∫⁻ V, G (V.ofLp, u)
    ∂Gauss.N (app (B - X.p • 1) (WithLp.toLp 2 x)) (B - X.p • 1)) m'.lintegral_prod_right'
  refine l.trans (Eq.trans (lintegral_congr fun V => ?_) (st.trans (r₁.trans (r₂.trans r₃)).symm))
  refine (lintegral_normal (X.p • B⁻¹ *ᵥ V.ofLp) (X.p • 1 - X.p ^ 2 • B⁻¹) (F := fun u => G (V.ofLp - u, u))
    (hG.comp ((measurable_id.const_sub _).prodMk measurable_id))).trans ?_
  simp only [app, one_mulVec, smul_mulVec, WithLp.ofLp_sub]

/-- The weight of the real vector u around the centre that is drawn from the vector W of a slot. -/
def Part.weight (X : Part ρ n) (c : Challenge) (w u W ω : Vec n ℝ) : ℝ≥0∞ := .ofReal (∏ i, dens (w i) (u i - X.centre c 0 W ω i))
theorem Part.measurable_real (X : Part ρ n) (c : Challenge) (w u : Vec n ℝ) {Y : Type} [MeasurableSpace Y] {f g : Y → Vec n ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun y => X.weight c w u (f y) (g y) :=
  ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => (measurable_dens _).comp
    (((measurable_pi_apply i).comp (X.measurable_centre c 0 hf hg)).const_sub _))
theorem Part.lintegral_real (X : Part ρ n) (c : Challenge) (w u W : Vec n ℝ) (a : ℝ≥0∞) :
    ∫⁻ ω, X.weight c w u W ω * a ∂normal n 1 =
      ∫⁻ y, .ofReal (∏ i, dens (w i) (u i - y i)) * a ∂Gauss.N (WithLp.toLp 2 ((X.υ / X.p) • scale c W))
        (X.D • 1 - (X.υ ^ 2 / X.p) • (times n c * (times n c)ᵀ)) := by
  rw [← lintegral_normal _ _ (F := fun y => .ofReal (∏ i, dens (w i) (u i - y i)) * a)
    ((ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => (measurable_dens _).comp (by fun_prop))).mul_const _)]
  simp only [Part.weight, Part.centre, scale_zero, sub_zero]
/-- A part that leaks nothing. -/
theorem Part.real_idle (hX : X.Fine) (h : X.υ = 0) (I : ρ.Places) (u W : Vec n ℝ) (a : ℝ≥0∞) :
    ∫⁻ ω, X.weight c (fun i => X.var I i - X.D) u W ω * a ∂normal n 1 = .ofReal (∏ i, dens (X.var I i) (u i)) * a := by
  rcases hX.spare.eq_or_lt with d | d
  · simp [Part.weight, Part.centre, h, ← d, scale_zero]
  rw [X.lintegral_real, h, zero_pow two_ne_zero, zero_div, zero_smul, zero_smul, sub_zero, smul_one_eq_diagonal,
    tilt d (hX.wide I) _ u measurable_const]
  simp
/-- The density of u around the drawn centre, joined with the vector of the slot, is the density around υ c x times the law of what is left
of the slot. -/
theorem Part.real_law (hX : X.Fine) (hc : Peak ρ.P c) (I : ρ.Places) (x u : Vec n ℝ) {G : Vec n ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, ∫⁻ ω', X.weight c (fun i => X.var I i - X.D) u (noised (X.p • 1) x ω) ω' *
      G (noised (X.p • 1) x ω - X.υ • (times n c)ᵀ *ᵥ fun i => u i / X.var I i) ∂normal n 1 ∂normal n 1 =
    .ofReal (∏ i, dens (X.var I i) (u i - (X.υ • scale c x) i)) * ∫⁻ ω, G (noised (X.p • 1 - X.charge I c) x ω) ∂normal n 1 := by
  by_cases h : X.υ = 0
  · have p : X.p = 0 := by rw [hX.reserve, h]; simp
    simp only [Part.real_idle hX h]
    simp [h, p, noised, Part.charge]
  have d : 0 < X.D := hX.spare.lt_of_ne fun e => h (hX.idle e.symm)
  have p : 0 < X.p := by have := hX.peak; rw [hX.reserve]; positivity
  have inv : (X.p • (1 : Square n))⁻¹ = X.p⁻¹ • 1 :=
    Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, inv_mul_cancel₀ p.ne', mul_one, one_smul])
  have rest : (X.p • 1 - (X.υ • times n c)ᵀ * diagonal (fun _ => X.D)⁻¹ * (X.υ • times n c)).PosSemidef := by
    convert (hc.psd (n := n)).smul (show 0 ≤ X.υ ^ 2 / X.D by positivity) using 1
    rw [show (diagonal (fun _ => X.D)⁻¹ : Square n) = X.D⁻¹ • 1 from (smul_one_eq_diagonal _).symm, smul_sub, smul_smul, hX.reserve,
      transpose_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul, smul_smul, smul_smul]
    congr 2 <;> ring
  have key := seen (PosDef.one.smul p) (X.υ • times n c) d (hX.wide I) rest (WithLp.toLp 2 x) (WithLp.toLp 2 u)
    (G := fun V => G V.ofLp) (hG.comp (by fun_prop))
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
  have e4 : ((X.υ • times n c)ᵀ * diagonal (X.var I)⁻¹) *ᵥ u = X.υ • (times n c)ᵀ *ᵥ fun i => u i / X.var I i := by
    rw [transpose_smul, Matrix.smul_mul, smul_mulVec, ← mulVec_mulVec]
    congr 2
    funext i
    rw [mulVec_diagonal, Pi.inv_apply, div_eq_inv_mul]
  rw [e1, e2] at key
  rw [lintegral_noised _ x hG, lintegral_noised _ x (F := fun W => ∫⁻ ω', X.weight c (fun i => X.var I i - X.D) u W ω' *
    G (W - X.υ • (times n c)ᵀ *ᵥ fun i => u i / X.var I i) ∂normal n 1) ((X.measurable_real c _ u measurable_fst measurable_snd).mul
      (hG.comp (measurable_fst.sub_const _))).lintegral_prod_right']
  simp only [X.lintegral_real c fun i => X.var I i - X.D]
  simp only [e3, WithLp.ofLp_sub, e4] at key
  refine key.trans ?_
  simp only [smul_mulVec, times_mulVec]
/-- The same for a response z on h nonces, around a centre with a known shift. -/
theorem Part.summed_law (hX : X.Fine) (hc : Peak ρ.P c) {h : ℕ} (h1 : 1 ≤ h) (I : ρ.Places) (x φ shift : Vec n ℝ) (z : Vec n ℤ)
    {G : Vec n ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, ∫⁻ ω', .ofReal (∏ i, dens (h * X.var I i - X.D) (z i - (X.centre c φ (noised (X.p • 1) x ω) ω' + shift) i)) *
      G (noised (X.p • 1) x ω - X.taken h I c φ shift z) ∂normal n 1 ∂normal n 1 =
    .ofReal (∏ i, dens (h * X.var I i) (z i - (X.υ • scale c x - scale c φ + shift) i)) *
      ∫⁻ ω, G (noised (X.p • 1 - (X.summed h).charge I c) x ω) ∂normal n 1 := by
  have key := Part.real_law (hX.summed h1) hc I x (fun i => z i + scale c φ i - shift i) hG
  refine Eq.trans (lintegral_congr fun ω => lintegral_congr fun ω' => ?_) (key.trans ?_) <;> congr 2 <;>
    refine prod_congr rfl fun i _ => congrArg _ ?_ <;> simp only [Part.centre, Part.summed, scale_zero, Pi.add_apply, Pi.sub_apply,
      Pi.zero_apply] <;> ring
end RimeCapped.Levers
