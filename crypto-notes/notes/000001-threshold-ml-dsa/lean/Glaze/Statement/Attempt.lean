import Glaze.Statement.Forced

/-! # Glaze, lemmas 5 and 9 (b): one attempt

For one attempt let `v_H = E + Σ_H θ̂'` be the secret exponential plus the padded and dithered scores of the `h` honest
signers. The cheaters add a total in `[a⁻, a⁺]`, and the attempt is released only if the sum lies in the window
`[Λ, Λ + W)`. Two facts make this test a rejection step for the honest responses.

* **The tilt** (`Release`, `Ratio`, `OneAttempt`; part (c) of Lemma 5). With the ideal exponential `E_∞`, the joint density
  of the honest nonces and `v_H` is that of nonces drawn from `𝒬`, under which each response `y + c x` is `N(0, Σ)` for
  every key, times `C e^{-v}` up to the comb's ripple. So, given `v_H`, the nonces have a density `Ξ` against `𝒬` with mean
  one, within `2.01 ε` of one, and of variance at most `1.001 ε²`.
* **The lack** (`Lack`, `LackConvex`, `MeanLack`; part (a) of Lemma 5 and part (b) of Lemma 9). The true exponential holds only the terms
  `0 ≤ K < n` of `E_∞`. On the values of `v_H` that can release, what is missing has mass at most `δ(a⁺) + δ'(a⁻)`, and
  the mean of this mass over the cheaters' coins is at most the mean of this bound at the greatest allowed length of each direction, for all entries that they
  committed.

**Model.** Nonces are real vectors, latents are uncut, and scores are real numbers, as in `LatentLaw`. So the cosets of the
images, the smoothing factors of part (b), the grid of scores and the cut of the radius (the terms `τ̄` and `f₃` of proofs/glaze.md) are left out of `Release`,
`OneAttempt` and `Lack`. So `OneAttempt` conditions on `v_H` alone, where that file conditions on
the images too. `Ratio` holds for nonces of any kind, on a coset of a lattice too, and bears a further relative error, which
is where the smoothing factors of that file enter. In `MeanLack` the rotations are exact, as in `Cheaters`, and the number of
cheaters is fixed. Its right side lacks the term of that file for the rounding of the rotation, the factor `1 + 10⁻⁵`, the
maximum over the number of honest signers, and the case of entries that are missing or name no interval, so it is smaller
than the `Z - 1` of that file. No claim here bounds the size of `Z - 1`, which `Game/Statement/Figures` does for the rows. -/
noncomputable section
namespace Glaze
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace Matrix

/-! ## The tilt -/
section Tilt
variable {h d m N : ℕ}

/-- The private draws of one honest signer: its latent, the noise of its nonce, and the dither of its score, normal with
mean `-r²/2` and deviation `r`. -/
def draws (P : Party d m) (r : ℝ) : Measure (Vec (m + 1) × Vec d × ℝ) :=
  (stdGaussian (Vec (m + 1))).prod ((multivariateGaussian 0 (P.cov - P.lift * P.liftᵀ)).prod (dither r))

/-- The joint measure of the honest nonces and `v_H`, with `E_∞` and independent signers. Like `E_∞`, it is not a
probability. -/
def joint (table : Fin N → ℝ) (P : Fin h → Party d m) (r : ℝ) : Measure ((Fin h → Vec d) × ℝ) :=
  ((tableLaw N table).prod (Measure.pi fun i => draws (P i) r)).map fun p =>
    (fun i => (P i).nonce (p.2 i).1 (p.2 i).2.1, p.1 + ∑ i, ((P i).padded (p.2 i).1 + (p.2 i).2.2))

/-- `𝒬`: independent nonces, each normal around `-c x` with covariance `Σ`, so that each response `y + c x` is `N(0, Σ)`. -/
def ideal (P : Fin h → Party d m) : Measure (Fin h → Vec d) :=
  Measure.pi fun i => multivariateGaussian (-(P i).shift) (P i).cov

/-- The premises on the honest signers: at least one, each meeting `Party.Ok` and the bound of the key check at `D₀ > 0`. -/
def Signers (P : Fin h → Party d m) (D₀ : ℝ) : Prop :=
  0 < h ∧ 0 < D₀ ∧ ∀ i, (P i).Ok ∧ (P i).shiftSq ≤ (P i).len ^ 2 - D₀ ^ 2

/-- **A pass is a rejection step.**
1. The joint measure has the density `C e^{-v} (1 + e(v - Σ θ_i(y_i)))` against `𝒬` and the length on the line, with
   `|e| ≤ ε(D₀)`, the comb's bound at `D₀`.
2. The measure of `v_H` alone is `E_∞` convolved with a normal of variance `V = Σ (B_i² + r²)` and mean `-V/2`. It reads
   neither a key nor a challenge. -/
def Release : Prop := ∀ (h d m N : ℕ) (table : Fin N → ℝ) (P : Fin h → Party d m) (r D₀ : ℝ), 0 < N → Signers P D₀ →
  (∃ e : ℝ → ℝ, Measurable e ∧ (∀ x, |e x| ≤ ripple table D₀) ∧
    joint table P r = ((ideal P).prod volume).withDensity fun p =>
      ENNReal.ofReal (level table * exp (-p.2) * (1 + e (p.2 - ∑ i, (P i).trueScore (p.1 i))))) ∧
  (joint table P r).map Prod.snd = Measure.conv (tableLaw N table) (dither √(∑ i, ((P i).len ^ 2 + r ^ 2)))

/-- The three bounds of Lemma 5 (c) on a density `Ξ` against `Q`. -/
def NearOne {Y : Type} [MeasurableSpace Y] (Q : Measure Y) (Ξ : Y → ℝ) (ε : ℝ) : Prop :=
  ∫ y, Ξ y ∂Q = 1 ∧ (∀ y, |Ξ y - 1| ≤ 2.01 * ε) ∧ ∫ y, (Ξ y - 1) ^ 2 ∂Q ≤ 1.001 * ε ^ 2

/-- **The ratio, for nonces of any kind.** Let weights against a probability `Q` be `(1 + e)(1 + η)`, with a ripple
`|e| ≤ ε ≤ 10⁻⁴` and a further error `|η| ≤ ε/10⁴`. Divided by their mean, they meet the three bounds. -/
def Ratio : Prop := ∀ (Y : Type) [MeasurableSpace Y] (Q : Measure Y) [IsProbabilityMeasure Q] (e η : Y → ℝ) (ε : ℝ),
  Measurable e → Measurable η → ε ≤ 1 / 10 ^ 4 → (∀ y, |e y| ≤ ε) → (∀ y, |η y| ≤ ε / 10 ^ 4) →
  NearOne Q (fun y => (1 + e y) * (1 + η y) / ∫ z, (1 + e z) * (1 + η z) ∂Q) ε

/-- **Lemma 5 (c), for real nonces and uncut latents.** Let `ε(D₀) ≤ ε ≤ 10⁻⁴`. The joint measure has the density
`f(v) Ξ(y, v)` against `𝒬` and the length on the line. Here `f` is a density of `v_H`, within `1 ± ε` of `C e^{-v}`, and for
each `v` the ratio `Ξ(·, v)` meets the three bounds. -/
def OneAttempt : Prop := ∀ (h d m N : ℕ) (table : Fin N → ℝ) (P : Fin h → Party d m) (r D₀ ε : ℝ), 0 < N → Signers P D₀ →
  ripple table D₀ ≤ ε → ε ≤ 1 / 10 ^ 4 →
  ∃ (f : ℝ → ℝ) (Ξ : (Fin h → Vec d) × ℝ → ℝ), Measurable f ∧ Measurable Ξ ∧
    joint table P r = ((ideal P).prod volume).withDensity (fun p => ENNReal.ofReal (f p.2 * Ξ p)) ∧
    (joint table P r).map Prod.snd = volume.withDensity (fun v => ENNReal.ofReal (f v)) ∧
    ∀ v, |f v - level table * exp (-v)| ≤ ε * (level table * exp (-v)) ∧ NearOne (ideal P) (fun y => Ξ (y, v)) ε
end Tilt

/-! ## The lack -/
section Lack

/-- The terms of `E_∞` whose integer `K` lies in the set `I`. -/
def tablePart (N : ℕ) (table : Fin N → ℝ) (I : Set ℤ) : Measure ℝ :=
  Measure.sum fun p : I × Fin N =>
    ENNReal.ofReal ((2 : ℝ) ^ (-(p.1.1 + 1)) / N) • Measure.dirac (p.1.1 * log 2 + table p.2)

/-- `L(x)`, the mass of `E_∞` on `[-x, 0)`. -/
def lowMass (N : ℕ) (table : Fin N → ℝ) (x : ℝ) : ℝ := (tableLaw N table (Set.Ico (-x) 0)).toReal

/-- `δ(a) = E L(a + θ̂_H - Λ)`, for `θ̂_H` normal with variance `s²` and mean `-s²/2`. -/
def lackLow (N : ℕ) (table : Fin N → ℝ) (s Λ a : ℝ) : ℝ := ∫ x, lowMass N table (a + x - Λ) ∂dither s

/-- `δ'(a) = 2⁻ⁿ E e^{-λ(a + θ̂_H - Λ - W + n ln 2)}`. -/
def lackHigh (n : ℕ) (s Λ W lam a : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ∫ x, exp (-lam * (a + x - Λ - W + n * log 2)) ∂dither s

/-- The lack: the terms `K < 0` on `[Λ - a⁺, ∞)`, and the terms `K ≥ n` below `Λ + W - a⁻`, each after the honest scores. -/
def lack (N : ℕ) (table : Fin N → ℝ) (n : ℕ) (s Λ W top bottom : ℝ) : Measure ℝ :=
  (Measure.conv (tablePart N table (Set.Iio 0)) (dither s)).restrict (Set.Ici (Λ - top)) +
    (Measure.conv (tablePart N table (Set.Ici n)) (dither s)).restrict (Set.Iio (Λ + W - bottom))

/-- **Lemma 5 (a), for uncut latents.** Let the table lie in `[0, ln 2)`.
1. The terms `0 ≤ K < n` have the mass `1 - 2⁻ⁿ` of the true exponential off the case of `n` ones.
2. On `[Λ - a⁺, Λ + W - a⁻)`, the measure of `v_H` under `E_∞` is at most that under these terms plus the lack.
3. The lack has mass at most `δ(a⁺) + δ'(a⁻)`, for every `λ > 0`. -/
def Lack : Prop := ∀ (N n : ℕ) (table : Fin N → ℝ) (s Λ W lam top bottom : ℝ), 0 < N →
  (∀ J, 0 ≤ table J ∧ table J < log 2) → 0 < lam →
  tablePart N table (Set.Ico 0 n) Set.univ = ENNReal.ofReal (1 - (2 : ℝ)⁻¹ ^ n) ∧
  (Measure.conv (tableLaw N table) (dither s)).restrict (Set.Ico (Λ - top) (Λ + W - bottom)) ≤
    Measure.conv (tablePart N table (Set.Ico 0 n)) (dither s) + lack N table n s Λ W top bottom ∧
  lack N table n s Λ W top bottom Set.univ ≤ ENNReal.ofReal (lackLow N table s Λ top + lackHigh n s Λ W lam bottom)

/-- **`δ` is convex.** Its slope at `a` is the density of the terms `K < 0` at `Λ - a`. Above the mean of the scores each of
these terms falls. Below it, they are the comb's whole density, which falls when the ripple and its slope are small, less
terms that rise. So a bound on the ripple at some `D₀ < s` is enough. -/
def LackConvex : Prop := ∀ (N : ℕ) (table : Fin N → ℝ) (s Λ D₀ : ℝ), 0 < N → (∀ J, 0 ≤ table J ∧ table J < log 2) →
  0 < D₀ → D₀ < s → ripple table D₀ * (1 + 1 / √(s ^ 2 - D₀ ^ 2)) ≤ 1 → ConvexOn ℝ Set.univ (lackLow N table s Λ)

/-- **Lemma 9 (b), for exact rotations.** In the setting of `Cheaters`, with `a⁺` and `a⁻` the largest and the least total
that the `m` cheaters can prove after their coins, let `δ` be convex, as `LackConvex` shows it. Take any `λ > 0` and `γ ≥ 0`.
1. The mean of `δ(a⁺) + δ'(a⁻) + γ e^{a⁺}` is at most the sum of the three means at independent `Y_i` and the largest
   weight, which reads nothing that the cheaters chose. The third term has the form of the `δ''` of proofs/glaze.md, which pays for
   the cut of the radius.
2. So the mean mass of the lack, which has no part for the cut here, is at most the sum of the first two of these means. -/
def MeanLack : Prop := ∀ (N n k m : ℕ) (table : Fin N → ℝ) (s Λ W lam γ : ℝ) (T : Type) [MeasurableSpace T]
  (τ : Measure T) [IsProbabilityMeasure τ] (rot : T → (Vec (k + 1) ≃ₗᵢ[ℝ] Vec (k + 1))) (I : Type) [Fintype I]
  [Nonempty I] [AddCommGroup I] [MeasurableSpace I] [MeasurableSingletonClass I] (lo hi : I → ℝ) (B ε βmax : ℝ)
  (dir key : Fin m → Vec (k + 1)) (idx : Fin m → I) (β : Fin m → ℝ),
  0 < N → (∀ J, 0 ≤ table J ∧ table J < log 2) → 0 < lam → 0 ≤ γ → ConvexOn ℝ Set.univ (lackLow N table s Λ) →
  Haar τ rot → Measurable (fun p : T × Vec (k + 1) => rot p.1 p.2) → 0 ≤ B → (∀ j, 0 ≤ lo j ∧ lo j ≤ hi j) →
  (∀ i, ‖dir i‖ = 1 ∧ ‖key i‖ = B) → (∀ i, 0 ≤ β i ∧ β i ≤ βmax) →
  let top : (Fin m → T × I) → ℝ := fun t => ∑ i, (-B ^ 2 / 2 + ε + β i *
    excess (lo (idx i + (t i).2)) (hi (idx i + (t i).2)) (-⟪key i, rot (t i).1 (dir i)⟫))
  let bottom : (Fin m → T × I) → ℝ := fun t => ∑ i, (-B ^ 2 / 2 - ε - β i *
    excess (lo (idx i + (t i).2)) (hi (idx i + (t i).2)) ⟪key i, rot (t i).1 (dir i)⟫)
  let free : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => excessLaw k B I lo hi
  ∫ t, (lackLow N table s Λ (top t) + lackHigh n s Λ W lam (bottom t) + γ * exp (top t))
      ∂Measure.pi (fun _ : Fin m => τ.prod (unif I)) ≤
    ∫ y, lackLow N table s Λ (∑ i, (-B ^ 2 / 2 + ε + βmax * y i)) ∂free +
    ∫ y, lackHigh n s Λ W lam (∑ i, (-B ^ 2 / 2 - ε - βmax * y i)) ∂free +
    ∫ y, γ * exp (∑ i, (-B ^ 2 / 2 + ε + βmax * y i)) ∂free ∧
  ∫⁻ t, lack N table n s Λ W (top t) (bottom t) Set.univ ∂Measure.pi (fun _ : Fin m => τ.prod (unif I)) ≤
    ENNReal.ofReal (∫ y, lackLow N table s Λ (∑ i, (-B ^ 2 / 2 + ε + βmax * y i)) ∂free +
      ∫ y, lackHigh n s Λ W lam (∑ i, (-B ^ 2 / 2 - ε - βmax * y i)) ∂free)
end Lack

end Glaze
