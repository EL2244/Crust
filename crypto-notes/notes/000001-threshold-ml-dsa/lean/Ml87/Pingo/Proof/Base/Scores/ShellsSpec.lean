import Ml87.Pingo.Statement.Base.Scores
-- A copy of `Pingo.Scores.Statement.Shells`, cut to what is used here.
/-! # Pingo: rank, shells and the latent (steps 3 and 5, Lemma 7 (a) of proofs/pingo.md) -/
noncomputable section
namespace Pingo.Scores
open MeasureTheory ProbabilityTheory Common Glaze Finset

/-- The chi distribution, given that the value is at most the cut. -/
def cutChi (n : ℕ) : Measure ℝ := (chiLaw n)[|Set.Iic (reach n 15)]

/-- The radius within shell `l`: the chi distribution, given that the value lies in the shell. -/
def within (n l : ℕ) : Measure ℝ := (chiLaw n)[|Set.Ioc (edge n l) (reach n l)]

/-- The distribution of the latent `g = ϱ O â` of an honest signer, for the rotation `O` and the shift `σ` of its toss. -/
def latent (n : ℕ) (O : Vec n ≃ₗᵢ[ℝ] Vec n) (σ : ℤ) : Measure (Vec n) :=
  shift.toMeasure.bind fun u => ((within n (shell (rank u σ))).prod (sphereLaw n)).map fun x => x.1 • O x.2

/-- The radius within shell `l`, given also that it passes 8. In dimension 257 only the lowest shell changes. -/
def within' (n l : ℕ) : Measure ℝ := (chiLaw n)[|Set.Ioc (max 8 (edge n l)) (reach n l)]

/-- The distribution of the latent with this floor on the radius. -/
def latent' (n : ℕ) (O : Vec n ≃ₗᵢ[ℝ] Vec n) (σ : ℤ) : Measure (Vec n) :=
  shift.toMeasure.bind fun u => ((within' n (shell (rank u σ))).prod (sphereLaw n)).map fun x => x.1 • O x.2

/-- **The count is the largest shell that the rank allows.** For a rank `r` in `[0, M)` it is below 16, it is at least `l`
exactly if `r < M p_l`, and `M p_(l+1) ≤ r < M p_l` at this shell. -/
def ShellLargest : Prop := ∀ r : ℤ, 0 ≤ r → r < ranks →
  shell r < 16 ∧ (∀ l, l ≤ shell r ↔ r < start l) ∧ start (shell r + 1) ≤ r ∧ r < start (shell r)

/-- **The printed integers are the ends**, rounded up at twelve bits. So the cut lies below `98377/2¹² < 24.018`. -/
def Ends : Prop := ∀ l < 16, ⌈2 ^ 12 * reach 257 l⌉ = ends l

/-- **Lemma 7 (a).** For every rotation and shift, the latent is the standard normal vector given that its length is at most
the cut. Its density is `e_c` times the standard normal one up to the cut and zero beyond, so at most `e_c` times it. -/
def LatentDensity : Prop := ∀ (n : ℕ) (O : Vec n ≃ₗᵢ[ℝ] Vec n) (σ : ℤ), 0 < n →
  IsProbabilityMeasure (latent n O σ) ∧
  latent n O σ = ENNReal.ofReal cutFactor • (stdGaussian (Vec n)).restrict (Metric.closedBall 0 (reach n 15)) ∧
  latent n O σ ≤ ENNReal.ofReal cutFactor • stdGaussian (Vec n)

/-- **Lemma 7 (a), with the floor at 8.** In dimension 257 each shell keeps a positive chance, and the density of the latent is at
most `e_c (1 + 2⁻¹¹⁰)` times the standard normal one. -/
def LatentFloor : Prop := (∀ l < 16, IsProbabilityMeasure (within' 257 l)) ∧ ∀ (O : Vec 257 ≃ₗᵢ[ℝ] Vec 257) (σ : ℤ),
  IsProbabilityMeasure (latent' 257 O σ) ∧
  latent' 257 O σ ≤ ENNReal.ofReal (cutFactor * (1 + 2⁻¹ ^ 110)) • stdGaussian (Vec 257)

end Pingo.Scores
