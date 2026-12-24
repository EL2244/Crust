import Glaze.Main

/-! # Glaze: the premises of the padded latent can be met

A party with a positive definite covariance, an invertible `κ`, `‖κ c‖ ≤ B` and room for the noise meets `Party.Ok`, and a
standard latent with independent noise exists on a product space. Both are shown at the sizes of `proofs/glaze.md` (a nonce of
`2816 = 11 · 256` coefficients and a latent of `257`), with the rest `X = 0` (the key check's bounds then hold trivially),
and at the smallest size with a rest that is not zero, so that the conclusions of `LatentLaw` hold for real laws. -/
noncomputable section
namespace Glaze.Witness
open MeasureTheory ProbabilityTheory Glaze
open scoped Matrix

/-- A standard latent and an independent noise of covariance `Q` exist: the coordinates of a product space. -/
theorem sources_exist (d m : ℕ) (Q : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure ((stdGaussian (Vec (m + 1))).prod (multivariateGaussian 0 Q)) ∧
    IndepFun Prod.fst Prod.snd ((stdGaussian (Vec (m + 1))).prod (multivariateGaussian 0 Q)) ∧
    ((stdGaussian (Vec (m + 1))).prod (multivariateGaussian 0 Q)).map Prod.fst = stdGaussian (Vec (m + 1)) ∧
    ((stdGaussian (Vec (m + 1))).prod (multivariateGaussian 0 Q)).map Prod.snd = multivariateGaussian 0 Q := by
  refine ⟨inferInstance, ?_, by simp [Measure.map_fst_prod], by simp [Measure.map_snd_prod]⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
  simp [Measure.map_fst_prod, Measure.map_snd_prod]

/-- A party for use at the sizes of `proofs/glaze.md`, with covariance `I`, rest `0`, `κ = I` and a challenge of length at most `B`. -/
def flatParty (d m : ℕ) (c : Vec m) (B : ℝ) : Party d m := ⟨1, 0, 1, c, B⟩

theorem flatParty_ok (d m : ℕ) (c : Vec m) (B : ℝ) (hc : ‖c‖ ≤ B) : (flatParty d m c B).Ok := by
  refine ⟨Matrix.PosDef.one, by simp [flatParty], ?_, ?_⟩
  · simpa [flatParty, Party.kc] using hc
  · simpa [flatParty, Party.lift] using Matrix.PosSemidef.one

/-- A party at the smallest size with a rest that is not zero: `Σ = 2`, `X = 1`, `κ = 1`, `c = 1`, `B = 2`. -/
def toyParty : Party 1 1 := ⟨(2 : ℝ) • 1, 1, 1, EuclideanSpace.single 0 1, 2⟩

theorem toyParty_ok : toyParty.Ok := by
  refine ⟨Matrix.PosDef.one.smul two_pos, by simp [toyParty], ?_, ?_⟩
  · simp [toyParty, Party.kc]
  · have : toyParty.cov - toyParty.lift * toyParty.liftᵀ = 1 := by
      simp only [toyParty, Party.lift, inv_one, Matrix.mul_one, Matrix.transpose_one]
      ext i j; fin_cases i; fin_cases j; simp; norm_num
    rw [this]; exact Matrix.PosSemidef.one

/-- At the sizes of `proofs/glaze.md` the premises of `LatentLaw` hold together, so its conclusion holds for a real law. -/
example (c : Vec 256) (hc : ‖c‖ ≤ 1) :
    ((stdGaussian (Vec 257)).prod (multivariateGaussian 0 ((flatParty 2816 256 c 1).cov -
      (flatParty 2816 256 c 1).lift * (flatParty 2816 256 c 1).liftᵀ))).map
      (fun p => (flatParty 2816 256 c 1).padded p.1) = gaussianReal (-1 / 2) 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := sources_exist 2816 256 ((flatParty 2816 256 c 1).cov -
      (flatParty 2816 256 c 1).lift * (flatParty 2816 256 c 1).liftᵀ)
  have := (latentLaw' 2816 256 (flatParty 2816 256 c 1) _ _ Prod.fst Prod.snd (flatParty_ok 2816 256 c 1 hc)
    measurable_fst measurable_snd h1 h2 h3).2.1
  simpa [flatParty] using this

end Glaze.Witness
