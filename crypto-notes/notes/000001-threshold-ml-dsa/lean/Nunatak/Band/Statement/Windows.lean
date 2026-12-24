import Common.Regularity.Statement
/-! # Windows with types: how far `A y` is from uniform when part of each coefficient stays hidden

Compare a run in which `w = A y` with the *ideal* run, in which `w` is uniform and independent of `y`. Suppose that what a run
shows leaves each coefficient of `y` and of `w` uniform on a translate of a set, its *shape*. Then the true chance of what is
shown, against its ideal chance, is a Fourier sum over the frequencies in `R_q^6` (`Density`), and the frequency 0 gives 1.
Two bounds serve for the other frequencies, one by moduli for those that live in few slots and one by squares for the rest.

The shape of a coefficient depends on a value `z` (the lengths of cells) and on its *type* (outside the band, in the band, or
opened whole). The types of all coefficients form a *pattern*. The bound by squares weighs patterns by a product of weights
of types. `Common.Regularity.Windows` holds the case of two types and fixed lengths, and the means over a uniform matrix.

The three claims here are steps of a proof of `SmallSigner` and `SmallDealer` (`Statement.Online`), and no other claim reads
them. Such a proof writes the distance of the views as a sum of gaps by `Density`, splits the frequencies by the number of
slots in which they live, bounds each part by `Moduli` or `Squares`, and takes the mean over a uniform matrix. The last two
steps, with their constants, belong to that proof and are not stated here. -/
noncomputable section
namespace Nunatak.Band
open Classical Finset Common Common.Regularity
open scoped BigOperators

/-- The mean character of the set `S` at the frequency `x`. -/
def meanChar (S : Finset Fq) (x : Fq) : ℂ := hat S x / #S
/-- The part, on the frequencies `F`, of the Fourier sum for the shapes `Y` and `W` at the point `b`. -/
def waveOn (A : Mat) (F : Finset (Vec 6 Fq)) (Y : Vec 5 (Finset Fq)) (W : Vec 6 (Finset Fq)) (b : Vec 6 Fq) : ℂ :=
  ∑ f ∈ F, ZMod.stdAddChar (∑ k, f k * b k) * (∏ k, meanChar (W k) (-f k)) * ∏ i, meanChar (Y i) (adj A f i)
/-- For `y` uniform on `c + Y` and `w` uniform on `c' + W`, the chance that `A y = w`, against `q^-1536`, is the whole Fourier sum at
`A c - c'`. -/
def Density : Prop := ∀ (A : Mat) (Y : Vec 5 (Finset Fq)) (W : Vec 6 (Finset Fq)) (c : Vec 5 Fq) (c' : Vec 6 Fq),
  (∀ i, (Y i).Nonempty) → (∀ k, (W k).Nonempty) →
  (𝔼 y ∈ Fintype.piFinset Y, 𝔼 w ∈ Fintype.piFinset W, if A.app (c + y) = c' + w then (q : ℂ) ^ 1536 else 0) =
    waveOn A univ Y W (A.app c - c')

/-- An ideal run on the uniform points of `Ω`. Each point has a value `z`, a pattern of types in `T` and a centre
`b = A c - c'`. The shape of a coefficient reads `z` and its own type alone. -/
structure Run (Ω Z T : Type) where
  (z : Ω → Z) (pattern : Ω → Vec 5 T × Vec 6 T) (centre : Ω → Vec 6 Fq)
  (shapeY : Z → Vec 5 (T → Finset Fq)) (shapeW : Z → Vec 6 (T → Finset Fq))
namespace Run
variable {Ω Z T : Type} [Fintype Ω] (r : Run Ω Z T)
/-- The shapes at a point. -/
def Y (ω : Ω) : Vec 5 (Finset Fq) := fun i => r.shapeY (r.z ω) i ((r.pattern ω).1 i)
def W (ω : Ω) : Vec 6 (Finset Fq) := fun k => r.shapeW (r.z ω) k ((r.pattern ω).2 k)
/-- What the frequencies `F` add to the mean of a test `D`. -/
def gap (A : Mat) (F : Finset (Vec 6 Fq)) (D : Ω → ℝ) : ℝ := ‖𝔼 ω, waveOn A F (r.Y ω) (r.W ω) (r.centre ω) * D ω‖
/-- Given `z`, and on each fixed pattern, the centre is at most uniform. This holds when the centre that the pattern would
give is uniform given `z`, as it is where `w` is uniform and independent of the rest. -/
def Flat : Prop := ∀ (z : Z) (π : Vec 5 T × Vec 6 T) (φ : Vec 6 Fq → ℝ), (∀ b, 0 ≤ φ b) →
  (𝔼 ω ∈ univ.filter (r.z · = z), if r.pattern ω = π then φ (r.centre ω) else 0) ≤ 𝔼 b, φ b
end Run
/-- **The bound by moduli.** -/
def Moduli : Prop := ∀ (Ω Z T : Type) [Fintype Ω] (r : Run Ω Z T) (A : Mat) (F : Finset (Vec 6 Fq)) (D : Ω → ℝ),
  (∀ ω, |D ω| ≤ 1) →
  r.gap A F D ≤ ∑ f ∈ F, 𝔼 ω, (∏ k, ‖meanChar (r.W ω k) (-f k)‖) * ∏ i, ‖meanChar (r.Y ω i) (adj A f i)‖
/-- **The bound by squares, with weights on types.** Let `a` and `a'` be positive weights. For each `z`, take the mean over all
points with that `z` of one over the weight of the point's pattern, where a point at which the test is zero counts as zero, and
let `C` bound these means. Then the gap is at most the root of `C` times the mean over `z` of a sum over frequencies,
in which each coefficient gives the weighted sum over its types of squared moduli.
(Cauchy–Schwarz and Parseval on each pattern, Cauchy–Schwarz over patterns, and Jensen over `z`.) -/
def Squares : Prop := ∀ (Ω Z T : Type) [Fintype Ω] [Fintype T] (r : Run Ω Z T) (A : Mat) (F : Finset (Vec 6 Fq))
    (D : Ω → ℝ) (a a' : T → ℝ) (C : ℝ), r.Flat → (∀ ω, |D ω| ≤ 1) → (∀ τ, 0 < a τ ∧ 0 < a' τ) →
  (∀ z, (𝔼 ω ∈ univ.filter (r.z · = z),
    if D ω = 0 then 0 else 1 / ((∏ i, a ((r.pattern ω).1 i)) * ∏ k, a' ((r.pattern ω).2 k))) ≤ C) →
  r.gap A F D ≤ √(C * 𝔼 ω, ∑ f ∈ F, (∏ k, ∑ τ, a' τ * ‖meanChar (r.shapeW (r.z ω) k τ) (-f k)‖ ^ 2) *
    ∏ i, ∑ τ, a τ * ‖meanChar (r.shapeY (r.z ω) i τ) (adj A f i)‖ ^ 2)
end Nunatak.Band
