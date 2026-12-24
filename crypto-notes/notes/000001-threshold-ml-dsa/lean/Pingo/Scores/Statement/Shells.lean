import Glaze.Statement.Latent
import Common.Dist

/-! # Pingo: rank, shells and the latent (steps 3 and 5, lemma 7 (a))

Before the toss a signer draws a uniform unit vector `â` and an integer `u`, uniform in `[0, M)` with `M = 2³²`. The toss gives
it a rotation `O` and a shift `σ`, uniform in `[0, M)`. Its *rank* is `(u + σ) mod M`. The chi distribution, cut at its upper
quantile `2⁻⁸⁶`, is split into sixteen *shells* at the tail chances `p₀ > ⋯ > p₁₅`. The rank names a shell, the signer draws a
radius `ϱ` within it, and its *latent* is `g = ϱ O â`. The rank is uniform as soon as one of `u` and `σ` is uniform and
independent of the other. So an honest radius has the cut chi distribution under every shift, and a cheater's shell has
its due chance for every integer `u` that it committed.

**Model.** Exact draws, in real arithmetic. The dimension `n` is free, and the design has `n = 257`. The rotation is any
orthogonal map that is independent of `â` and `u`. In the protocol these two are drawn first, and masks hide them until the toss
is fixed. That the toss then reads nothing of them is shown in the games on masks of `proofs/pingo.md`, and is a premise here. The programs of a signer draw no
radius below 8. The forms `within'` and
`latent'` take this floor into the exact draw, at the further factor `1 + 2⁻¹¹⁰` (`LatentFloor`). -/
noncomputable section
namespace Pingo.Scores
open MeasureTheory ProbabilityTheory Common Glaze Finset

/-- `M`, the number of ranks. -/
abbrev ranks : ℕ := 2 ^ 32

/-- The uniform distribution on `[0, M)`, of `u` and of the shift `σ`. -/
def shift : PMF ℤ := interval 0 (ranks - 1)

/-- The rank `(u + σ) mod M`, for any integers. -/
def rank (u σ : ℤ) : ℤ := (u + σ) % ranks

/-- `M p_l`, an integer. It is zero from `l = 16` on. -/
def start (l : ℕ) : ℕ := [2 ^ 32, 3 * 2 ^ 30, 2 ^ 31, 3 * 2 ^ 29, 2 ^ 30, 5 * 2 ^ 27, 3 * 2 ^ 27, 3 * 2 ^ 26, 3 * 2 ^ 25,
  5 * 2 ^ 23, 2 ^ 24, 2 ^ 22, 2 ^ 19, 2 ^ 15, 2 ^ 9, 1].getD l 0

/-- `p_l`, the tail chance at which shell `l` begins. -/
def chance (l : ℕ) : ℝ := start l / ranks

/-- The shell of a rank, as a signer computes it: the count of `l` in `1, …, 15` with `r < M p_l`. -/
def shell (r : ℤ) : ℕ := #{l ∈ Icc 1 15 | r < start l}

/-- The chance `2⁻⁸⁶` that is cut from the upper tail. -/
def cut : ℝ := 2⁻¹ ^ 86

/-- `e_c = (1 - 2⁻⁸⁶)⁻¹`, the price of the cut. -/
def cutFactor : ℝ := (1 - cut)⁻¹

/-- The chance that the uncut chi value passes `r`. -/
def tail (n : ℕ) (r : ℝ) : ℝ := (chiLaw n).real (Set.Ioi r)

/-- The radius at which shell `l` begins: the least `r ≥ 0` with an uncut tail chance of at most `2⁻⁸⁶ + (1 - 2⁻⁸⁶) p_l`. -/
def edge (n l : ℕ) : ℝ := sInf {r | 0 ≤ r ∧ tail n r ≤ cut + (1 - cut) * chance l}

/-- `q_l`, the radius at which shell `l` ends. The last one, `q₁₅`, is the cut. -/
def reach (n l : ℕ) : ℝ := edge n (l + 1)

/-- `H_l`, the integers that stand for `⌈2¹² q_l⌉` in the relation, as the specification prints them. -/
def ends (l : ℕ) : ℕ := [63636, 65579, 66504, 67542, 68525, 69432, 70491, 71416, 72454, 73427, 74743, 76474, 78477, 81068,
  84377, 98377].getD l 0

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

/-- **The rank is uniform**, for every integer `u` under a uniform shift, and for every shift under a uniform `u`. -/
def RankUniform : Prop := ∀ a : ℤ, shift.map (rank a) = shift ∧ shift.map (rank · a) = shift

/-- **The count is the largest shell that the rank allows.** For a rank `r` in `[0, M)` it is below 16, it is at least `l`
exactly if `r < M p_l`, and `M p_(l+1) ≤ r < M p_l` at this shell. -/
def ShellLargest : Prop := ∀ r : ℤ, 0 ≤ r → r < ranks →
  shell r < 16 ∧ (∀ l, l ≤ shell r ↔ r < start l) ∧ start (shell r + 1) ≤ r ∧ r < start (shell r)

/-- **Each shell has its due chance.** For every integer `u`, a uniform shift gives shell `l` the chance `p_l - p_(l+1)`. -/
def ShellChance : Prop := ∀ (u : ℤ) (l : ℕ),
  shift.map (fun σ => shell (rank u σ)) l = ENNReal.ofReal (chance l - chance (l + 1))

/-- **The ends of the shells.** The first shell begins at zero, the radii rise, and the cut distribution has the tail
chance `p_l` at the start of shell `l`. The uncut distribution has the tail chance `2⁻⁸⁶` at the cut. -/
def Edges : Prop := ∀ n : ℕ, 0 < n → edge n 0 = 0 ∧ (∀ l < 16, edge n l < reach n l) ∧
  (∀ l ≤ 16, (cutChi n).real (Set.Ioi (edge n l)) = chance l) ∧ tail n (reach n 15) = cut

/-- **The printed integers are the ends**, rounded up at twelve bits. So the cut lies below `98377/2¹² < 24.018`. -/
def Ends : Prop := ∀ l < 16, ⌈2 ^ 12 * reach 257 l⌉ = ends l

/-- **A radius drawn within the shell of a uniform rank has the cut chi distribution**, under every shift. -/
def Radius : Prop := ∀ (n : ℕ) (σ : ℤ), 0 < n →
  (shift.toMeasure.bind fun u => within n (shell (rank u σ))) = cutChi n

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
