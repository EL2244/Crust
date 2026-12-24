import Mathlib
/-! # Private noise cannot be judged alone

Each of `T` parties adds noise from private coins, and the sum of the noise enters the signature. A judge decides on each
party from public data and that party's noise alone. This covers any proved statement on the noise, such as a range
proof, and even the noise itself. The public data, which hold the judge's coins too, are independent of all noise. So the
judge reads neither the signature nor the challenge, an opened sum or another party's commitment, and this premise
carries the bound. No claim ties the larger variance to a failed attempt.

The cheaters agree on one honest sample and all use it. Each looks honest, and their noise adds up in line.
Ways out: a test of the correlation with a released sum, a public permutation after a commitment, a proof of where the
noise came from, spot checks, and audits. -/
noncomputable section
namespace LowerBounds.Certificates
open Classical MeasureTheory ProbabilityTheory Finset

variable {ι E D : Type} [Fintype ι] [MeasurableSpace E] [MeasurableSpace D]

/-- Independent samples of `ν`: one for each party (`some j`) and one that the cheaters share (`none`). -/
def samples (ι : Type) [Fintype ι] (ν : Measure E) : Measure (Option ι → E) := Measure.pi fun _ => ν

/-- The noise of party `j` when the parties in `C` use the shared sample. With `C` empty all are honest. -/
def noise (C : Finset ι) (ω : Option ι → E) (j : ι) : E := if j ∈ C then ω none else ω (some j)

/-- The chance that the judge names a party in `P` when the parties in `C` cheat. It names `j` if the pair of public data and
`j`'s noise lies in `test j`. -/
def named (δ : Measure D) (ν : Measure E) (test : ι → Set (D × E)) (C P : Finset ι) : ℝ :=
  (δ.prod (samples ι ν)).real {u | ∃ j ∈ P, (u.1, noise C u.2 j) ∈ test j}

/-- **One shared sample looks honest.** If the judge names each party with chance at most `ε` when all are honest, it names
one of `f` cheaters with chance at most `f ε`. -/
def SharedSample : Prop :=
  ∀ (ι E D : Type) [Fintype ι] [MeasurableSpace E] [MeasurableSpace D] (δ : Measure D) (ν : Measure E)
    [IsProbabilityMeasure δ] [IsProbabilityMeasure ν] (test : ι → Set (D × E)), (∀ j, MeasurableSet (test j)) →
      ∀ ε : ℝ, (∀ j, named δ ν test ∅ {j} ≤ ε) → ∀ C : Finset ι, named δ ν test C C ≤ C.card * ε

/-- **The summed variance grows.** Let `φ` read one coefficient of the noise, with variance `σ²`. Beside `f` cheaters the sum
over all `T` parties has variance `(f² + T - f) σ²`, which is `T σ²` for `f = 0`. -/
def SummedVariance : Prop :=
  ∀ (ι E : Type) [Fintype ι] [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] (φ : E → ℝ),
    MemLp φ 2 ν → ∀ C : Finset ι,
      variance (fun ω => ∑ j, φ (noise C ω j)) (samples ι ν) =
        ((C.card : ℝ) ^ 2 + Fintype.card ι - C.card) * variance φ ν

/-- **No noise of the honest variance has a sum of larger variance.** Whatever ties the noise of the `f` cheaters together, if
each has variance `σ²` then their sum has variance at most `f² σ²`. Noise that only passes a range or norm test can do worse,
at the edge of the range. -/
def SharedIsWorst : Prop :=
  ∀ (ι Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) (C : Finset ι) (v : ℝ),
    (∀ j ∈ C, MemLp (X j) 2 μ ∧ variance (X j) μ = v) →
      variance (fun ω => ∑ j ∈ C, X j ω) μ ≤ (C.card : ℝ) ^ 2 * v

/-- **At `T = 17` and `f = 16`** the standard deviation grows by a factor between 3.88 and 3.89. -/
def Growth17 : Prop := (3.88 : ℝ) < √((16 ^ 2 + 17 - 16) / 17) ∧ √((16 ^ 2 + 17 - 16) / 17) < (3.89 : ℝ)

end LowerBounds.Certificates
