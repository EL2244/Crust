import Moulin.Statement.Verdict
/-! # One block of attempts is close to its simulation

The four attempts of a block share the values that the Hadamard matrix mixes, so their nonces are not independent. The
rejection theorem bounds all events over many blocks by a power of their simulated chance. Repeating one strategy on many
blocks turns that bound into a bound on the statistical distance for one block: a gap between the real and the simulated
chance of an event would add up over the blocks and become visible. So no test on the outcomes of a block can see a
dependence between its attempts above about `2^-30`. The gap holds for one block and would add up over blocks, so it is no
security bound. That bound is `Verdict.Hides`. -/
noncomputable section
namespace Moulin.OneBlock
open Common Finset MeasureTheory Moulin.Rejection
open scoped ENNReal

/-- **Repetition.** If each event of `N` independent draws from `μ` is bounded by a monotone function of its chance under
`ν`, then the gap `d = μ S - ν S` of any event `S` satisfies `1 - u ≤ bound u` at `u = exp (-N d²/2)`. -/
def Repetition : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (N : ℕ)
    (bound : ℝ≥0∞ → ℝ≥0∞), Monotone bound →
    (∀ E, MeasurableSet E → Measure.pi (fun _ : Fin N => μ) E ≤ bound (Measure.pi (fun _ : Fin N => ν) E)) →
    ∀ S, MeasurableSet S →
      ENNReal.ofReal (1 - Real.exp (-(N * (μ.real S - ν.real S) ^ 2 / 2))) ≤
        bound (ENNReal.ofReal (Real.exp (-(N * (μ.real S - ν.real S) ^ 2 / 2))))

/-- The bound on the gap, about `2^-30.7`. -/
def gap : ℝ := 1.2 / 2 ^ 31

/-- **One block.** For every environment on one block, adaptive and with coins of its own, each event has real and
simulated chances within `gap` of each other. -/
def Close (k : ℕ) : Prop :=
  ∀ (A Ω : Type) [Countable A] [MeasurableSpace Ω] (T : Test A k) (B : ℝ), 0 < B → B ≤ 0.06273 → T.Fair B →
  ∀ (Z : Environment Ω A k 1) (t : ℕ) (S : Set (History Ω k t)), MeasurableSet S →
    |(chance (fun _ => T) Z t S).toReal - (chance (fun _ => T.ideal) Z t S).toReal| ≤ gap

/-- The mean over a uniform block. -/
def mean (f : Block → ℝ) : ℝ := (∑ β, f β) / Fintype.card Block
/-- The probability that attempt `j` of the block `β` passes the test `a`. Given the block, attempts pass independently. -/
def passes {A : Type} {k : ℕ} (T : Test A k) (a : A) (j : Fin 4) (β : Block) : ℝ := ∑ o, T.p a o (β.nonce j)

/-- **Accept bits.** An attempt passes with its public probability, and two attempts of one block pass with a covariance
of at most three times the gap, whatever their shifts. -/
def AcceptBits (k : ℕ) : Prop :=
  ∀ (A : Type) [Countable A] (T : Test A k) (B : ℝ), 0 < B → B ≤ 0.06273 → T.Fair B →
  ∀ (a a' : A) (j j' : Fin 4), j ≠ j' →
    |mean (passes T a j) - ∑ o, T.p₀ a o| ≤ gap ∧
    |mean (fun β => passes T a j β * passes T a' j' β) - mean (passes T a j) * mean (passes T a' j')| ≤ 3 * gap

/-- **The real test.** Under a key that passes the key test, for any opened values and filtered challenges, an attempt
passes with the public probability, and two attempts of one block have nearly uncorrelated accept bits. -/
def RealTest : Prop := ∀ ρ ∈ [Row.small, Row.large], ∀ s, KeyTest s → ∀ (a a' : Fp × Challenge) (j j' : Fin 4), j ≠ j' →
  |mean (passes (Verdict.test ρ s) a j) - publicChance ρ a.1| ≤ gap ∧
  |mean (fun β => passes (Verdict.test ρ s) a j β * passes (Verdict.test ρ s) a' j' β) -
    mean (passes (Verdict.test ρ s) a j) * mean (passes (Verdict.test ρ s) a' j')| ≤ 3 * gap

/-- The bounds follow from the rejection theorem, and for the real test also from the verdict theorem. -/
def Claim : Prop := Moulin.Rejection.Claim → (∀ k ≥ 1, Close k ∧ AcceptBits k) ∧ (Verdict.Fair → RealTest)
end Moulin.OneBlock
