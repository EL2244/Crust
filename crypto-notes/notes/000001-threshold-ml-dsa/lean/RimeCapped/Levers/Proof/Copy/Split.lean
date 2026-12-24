import RimeCapped.Proof.Copy.Split
import RimeCapped.Levers.Proof.Books
/-! # Splitting a slot off the pool, in one part -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function MeasureTheory ProbabilityTheory Matrix Common Levers.Row
open scoped ENNReal MatrixOrder
variable {ρ : Row} {n : ℕ}

/-- The pool that is left and the vector of the new slot are independent. -/
theorem Part.split_law {X : Part ρ n} (hX : X.Fine) {b : Books ρ} (h : (X.left b - X.p • 1).PosSemidef) (x : Vec n ℝ)
    {G : Vec n ℝ × Vec n ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ξ, ∫⁻ ω, G (noised (X.left b) x ξ - X.split b (noised (X.left b) x ξ) ω, X.split b (noised (X.left b) x ξ) ω)
      ∂normal n 1 ∂normal n 1 =
    ∫⁻ ξ, ∫⁻ ω, G (noised (X.left b - X.p • 1) x ξ, noised (X.p • 1) x ω) ∂normal n 1 ∂normal n 1 := by
  rcases hX.p_nonneg.eq_or_lt with z | z
  · simp [Part.split, noised, ← z]
  set B := X.left b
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
  have m : Measurable fun v : Vec n ℝ × Vec n ℝ => G (v.1 - X.split b v.1 v.2, X.split b v.1 v.2) := by
    have : Measurable fun v : Vec n ℝ × Vec n ℝ => X.split b v.1 v.2 :=
      (((Continuous.matrix_mulVec continuous_const continuous_fst).const_smul X.p).add
        (Continuous.matrix_mulVec continuous_const continuous_snd)).measurable
    exact hG.comp ((measurable_fst.sub this).prodMk this)
  have m' : Measurable fun v : Vec n ℝ × Gauss.E (Fin (n * 256)) => G (v.2.ofLp, v.1) := hG.comp (by fun_prop)
  have l := lintegral_noised B x (F := fun V => ∫⁻ ω, G (V - X.split b V ω, X.split b V ω) ∂normal n 1) m.lintegral_prod_right'
  have r₁ := swap_maps (normal n 1) (measurable_noised (B - X.p • 1) x) (measurable_noised (X.p • 1) x) hG
  have r₂ := lintegral_congr (μ := normal n 1) fun ω =>
    lintegral_noised (B - X.p • 1) x (F := fun V => G (V, noised (X.p • 1) x ω)) (hG.comp measurable_prodMk_right)
  have r₃ := lintegral_noised (X.p • 1) x (F := fun u => ∫⁻ V, G (V.ofLp, u)
    ∂Gauss.N (Flurry.Bridged.app (B - X.p • 1) (WithLp.toLp 2 x)) (B - X.p • 1)) m'.lintegral_prod_right'
  refine l.trans (Eq.trans (lintegral_congr fun V => ?_) (st.trans (r₁.trans (r₂.trans r₃)).symm))
  refine (lintegral_normal (X.p • B⁻¹ *ᵥ V.ofLp) (X.p • 1 - X.p ^ 2 • B⁻¹) (F := fun u => G (V.ofLp - u, u))
    (hG.comp ((measurable_id.const_sub _).prodMk measurable_id))).trans ?_
  simp only [Flurry.Bridged.app, one_mulVec, smul_mulVec, WithLp.ofLp_sub]
end RimeCapped.Levers
