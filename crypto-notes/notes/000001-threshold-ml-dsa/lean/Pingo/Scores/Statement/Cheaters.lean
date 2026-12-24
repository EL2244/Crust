import Pingo.Scores.Statement.Attempt
import Pingo.Relation.Statement.Sound
import Glaze.Statement.Forced

/-! # Pingo: the cheaters' scores and the mean mass of the lack (lemma 8 (b), and the first step of lemma 10)

A cheater fixes `(κ, a, u)` before the toss. The toss then gives it a shift and a rotation. Its extreme scores `m⁺` and `m⁻` read
three numbers: the highest shell `l` that its rank allows, the cosine `-ω` between `k` and `O a`, and the stretch `ν ≤ 1 + 2⁻¹⁰`. The pair
`(l, ω)` has one distribution for all entries (`Independent`). So the mean of a monotone function of the extreme totals is largest
at `ν = 1 + 2⁻¹⁰` (`Largest`), and the mean mass of the lack has a bound that reads only the row (`MeanLack`). This file also defines
that bound, `Z`, and the chance of a total beyond 7.3 nats. The file `proofs/pingo.md` takes both from a program, and no claim here gives their size.

**Model.** The rotation is exact (`Exact`), as a Haar rotation is, the shift is uniform and independent of it, and the tosses of the cheaters are independent of one another. The
challenge is fixed before the toss. In `MeanLack` the toss of a cheater has any distribution of at most `k` times this one, which
is how the lemma on computed rotations enters, with `k = 1 + 2^(-21.5)`. The first unit vector stands for a direction `a` that is
zero before the rotation acts on it. -/
noncomputable section
namespace Pingo.Scores
open MeasureTheory Finset Classical Glaze JointTest Pingo.Coin Pingo.Relation
open Common hiding Vec
open scoped ENNReal

/-- The distribution of `(l, ω)`: a shell with its due chance, and the first coordinate of an independent uniform unit vector. -/
def free : Measure (ℕ × ℝ) := (shift.map shell).toMeasure.prod (projLaw 256 1)

/-- The largest stretch. -/
def stretch : ℝ := 1 + 1 / 2 ^ 10

/-- The distribution of `m̄⁺` of one cheater. -/
def topLaw (r : Row) : PMF ℤ := mix free fun x => pure (upper (dev r) (mu r) stretch (reach 257 x.1) x.2)

/-- The distribution of `m̄⁻` of one cheater. -/
def bottomLaw (r : Row) : PMF ℤ := mix free fun x => pure (lower (dev r) (mu r) stretch (reach 257 x.1) x.2)

/-- `m̄⁺`, the sum over independent cheaters. -/
def tops (J : Type) [Fintype J] (r : Row) : PMF ℤ := (indep fun _ : J => topLaw r).map fun m => ∑ j, m j

/-- `m̄⁻`, the sum over independent cheaters. -/
def bottoms (J : Type) [Fintype J] (r : Row) : PMF ℤ := (indep fun _ : J => bottomLaw r).map fun m => ∑ j, m j

/-- The mass of the lack, which is zero where `m^± = ∓∞`. -/
def lackMass (r : Row) (p : PMF ℤ) : WithBot ℤ → WithTop ℤ → ℝ≥0∞
  | (top : ℤ), (bottom : ℤ) => ∑' v, r.lack p top bottom v
  | _, _ => 0

/-- `E[δ⁺(m̄⁺) + δ⁻(m̄⁻)]` for the cheaters `J` and an honest total from `p`. -/
def lackMean (J : Type) [Fintype J] (r : Row) (p : PMF ℤ) : ℝ≥0∞ :=
  mean (tops J r) (r.deltaPlus p) + mean (bottoms J r) (r.deltaMinus p)

/-- The chance that `n_H + m̄⁺` passes 7.3 nats, plus the chance that `n_H + m̄⁻` lies below `-7.3` nats. -/
def tailMean (J : Type) [Fintype J] (r : Row) (p : PMF ℤ) : ℝ≥0∞ :=
  mean (tops J r) (fun m => mean p fun n => ind (7.3 < (n + m : ℤ) * delta)) +
    mean (bottoms J r) fun m => mean p fun n => ind ((n + m : ℤ) * delta < -7.3)

/-- The largest value over the numbers `k ≤ min(f, T' - 1)` of cheaters among the `T'` active signers. -/
def worst (r : Row) (g : (J : Type) → [Fintype J] → Row → PMF ℤ → ℝ≥0∞) : ℝ≥0∞ :=
  (range (min r.f (r.active - 1) + 1)).sup fun k => g (Fin k) r (honestTotal (Fin (r.active - k)) (dev r))

/-- `Z` of the theorem. -/
def rowZ (r : Row) : ℝ := 1 + (1 + 1 / 10 ^ 5) * (worst r lackMean).toReal

/-- The bound on the chance of a total beyond 7.3 nats, with the same factor for computed rotations. -/
def rowTail (r : Row) : ℝ := (1 + 1 / 10 ^ 5) * (worst r tailMean).toReal

section Claims
variable (J T : Type) [Fintype J] [MeasurableSpace T] (τ : Measure T) (rot : T → Vec 257 ≃ₗᵢ[ℝ] Vec 257)

/-- On a probability space, the rotation sends each fixed unit vector to a uniform unit vector. A Haar rotation does so (Glaze's
`ForcedDirection`), and no claim reads more of it. -/
def Exact : Prop := IsProbabilityMeasure τ ∧ (∀ a, ‖a‖ = 1 → τ.map (rot · a) = sphereLaw 257) ∧
  Measurable fun p : T × Vec 257 => rot p.1 p.2

variable {J T} (r : Row) (c : Fin 256 → ℤ) (x : J → Option Early) (t : J → T × ℤ)
/-- `m⁺`, for the rotations and shifts `t`. -/
def topOf : WithBot ℤ := ∑ j, plus r (reach 257) c (rot (t j).1) (t j).2 (x j)
/-- `m⁻`. -/
def bottomOf : WithTop ℤ := ∑ j, minus r (reach 257) c (rot (t j).1) (t j).2 (x j)
end Claims

/-- **Lemma 8 (b), first part.** Fix all entries and the challenge, and then draw shifts and rotations. The pairs `(l_j, ω_j)` are
independent, and each has the distribution `free`. -/
def Independent : Prop := ∀ (J T : Type) [Fintype J] [MeasurableSpace T] (τ : Measure T) (rot : T → Vec 257 ≃ₗᵢ[ℝ] Vec 257)
  (r : Row) (c : Fin 256 → ℤ) (x : J → Early), Exact T τ rot →
  (Measure.pi fun _ : J => τ.prod shift.toMeasure).map (fun t j => ((x j).top (t j).2, (x j).omega r c (rot (t j).1))) =
    Measure.pi fun _ => free

/-- **Lemma 8 (b), second part.** For all entries, missing or not, the mean of a nondecreasing function of `m⁺` is at most its mean
at `m̄⁺`, and the mean of a nonincreasing function of `m⁻` is at most its mean at `m̄⁻`. -/
def Largest : Prop := ∀ (J T : Type) [Fintype J] [MeasurableSpace T] (τ : Measure T) (rot : T → Vec 257 ≃ₗᵢ[ℝ] Vec 257)
  (r : Row) (c : Fin 256 → ℤ) (x : J → Option Early), Exact T τ rot →
  (∀ F : WithBot ℤ → ℝ≥0∞, Monotone F →
    ∫⁻ t, F (topOf rot r c x t) ∂(Measure.pi fun _ : J => τ.prod shift.toMeasure) ≤ mean (tops J r) fun m => F m) ∧
  ∀ F : WithTop ℤ → ℝ≥0∞, Antitone F →
    ∫⁻ t, F (bottomOf rot r c x t) ∂(Measure.pi fun _ : J => τ.prod shift.toMeasure) ≤ mean (bottoms J r) fun m => F m

/-- **The mean mass of the lack.** Let the toss of each cheater have at most `k` times the exact distribution. Then the lack has a
mean mass of at most `(1 + ε) k^|J| E[δ⁺(m̄⁺) + δ⁻(m̄⁻)]`, for each challenge, all entries and each distribution of the honest total. -/
def MeanLack : Prop := ∀ (J T : Type) [Fintype J] [MeasurableSpace T] (τ : Measure T) (rot : T → Vec 257 ≃ₗᵢ[ℝ] Vec 257)
  (r : Row) (c : Fin 256 → ℤ) (x : J → Option Early) (p : PMF ℤ) (k : ℝ) (ν : J → Measure (T × ℤ))
  [∀ j, IsProbabilityMeasure (ν j)], Exact T τ rot → (∀ j, ν j ≤ ENNReal.ofReal k • τ.prod shift.toMeasure) →
  ∫⁻ t, lackMass r p (topOf rot r c x t) (bottomOf rot r c x t) ∂Measure.pi ν ≤
    .ofReal (1 + eps) * .ofReal k ^ Fintype.card J * lackMean J r p

/-- **The figures of this step.** The factor `1 + 10⁻⁵` covers `ε` and the computed rotations of up to 16 cheaters. On each row the
largest mean is finite, so `Z` is the number of `proofs/pingo.md`, and a cheater's `m̄⁺` is at most 4.1 nats. -/
def LackFigures : Prop := (∀ f ≤ 16, (1 + eps) * (1 + (2 : ℝ) ^ (-21.5 : ℝ)) ^ f ≤ 1 + 1 / 10 ^ 5) ∧
  ∀ r ∈ rows, worst r lackMean ≠ ⊤ ∧ ∀ m ∈ (topLaw r).support, m * delta ≤ 4.1

end Pingo.Scores
