import Glaze.Statement.Latent

/-! # Glaze, lemma 3: the forced radius

A cheater would like its latent long and lined up with its key vector, so that it claims a large score. Glaze takes
both choices away. Before a joint coin, the party commits to a direction `a` and to secret indices. The coin then gives,
for each party and attempt, a rotation `O` drawn from the Haar law and a uniform shift of the indices, which name the
interval `[q_j, q_{j+1}]` of the chi law in which the radius `ρ` must lie. When the attempt is called, the party proves
that its score is `-B²/2 - ρ ⟨k, O a⟩/2^{12}` up to a tolerance `ε`, with `ρ` in the named interval.

Write `ξ = -⟨k, O â⟩` for the unit direction `â = a/‖a‖`, and `β = ‖a‖/2^{12}`, which the commitment fixes. The lemma:
whatever was committed, `O â` is uniform on the sphere and the interval has its due chance (`ForcedDirection`,
`ForcedScore`); the only choice left is the radius, and the score is linear in it, so it lies between
`-B²/2 - ε - β Y⁻` and `-B²/2 + ε + β Y`, where `Y = q_{j+1} ξ₊ - q_j ξ₋` (`Relation`); and for every convex increasing
`f`, the mean of `f` of the cheaters' largest total is largest with every `β` at the top of its range (`TopRadius`,
`Cheaters`), by Jensen's inequality, since the mean of `Y` is at least zero.

**Model.** Real arithmetic, with an exact Haar rotation (`proofs/glaze.md` rounds it at random to 14 bits, and pays for this with a further
term and a part of the tolerance). The Haar law is given by its invariance: the coin's space carries a law that some measure-preserving map
turns from `O` into `O Q`, for each fixed rotation `Q`. The indices live in any finite additive group, shifted by a
uniform element, and each index names an interval by any ends `0 ≤ q_j ≤ q_{j+1}`; the two shifts of length 32 in that file
are one case. Coins for different cheaters are independent, as the hash of the toss there gives them. The key vectors `k = (κc, ς)`,
and so the challenge, are fixed before the coin, as Lemma 3 there takes them; in the protocol `c` is formed after
the toss, and Games 7 and 8 there (the first paragraph of the section on the tilted draw), not stated here, argue that the picked
challenge has a distribution fixed at the toss. Here `‖k‖ = B` exactly and the direction is a unit vector; the rounding of `ς`, of the rotation and
of the committed `a = ⌊2^{12} â⌉` is what the tolerance there covers. -/
noncomputable section
namespace Glaze
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

/-- The coin's rotation is Haar: for each fixed rotation `Q`, some map of the coin's space that keeps its law `τ` turns
each rotation `O` into `O Q`. -/
def Haar {n : ℕ} {T : Type} [MeasurableSpace T] (τ : Measure T) (rot : T → (Vec n ≃ₗᵢ[ℝ] Vec n)) : Prop :=
  ∀ Q : Vec n ≃ₗᵢ[ℝ] Vec n, ∃ f : T → T, MeasurePreserving f τ τ ∧ ∀ t, rot (f t) = Q.trans (rot t)

/-- The law of `ξ` when the direction is uniform and `‖k‖ = B`: `B` times the first coordinate of a uniform unit
vector in `ℝ^{n+1}`. -/
def projLaw (n : ℕ) (B : ℝ) : Measure ℝ := (sphereLaw (n + 1)).map fun u => B * u 0

/-- The uniform law on a finite type. -/
def unif (I : Type) [Fintype I] [MeasurableSpace I] : Measure I := (Fintype.card I : ENNReal)⁻¹ • Measure.count

/-- `Y = q_{j+1} ξ₊ - q_j ξ₋`: the most that `ρ ξ` reaches for a radius `ρ` in `[q_j, q_{j+1}]`. -/
def excess (lo hi ξ : ℝ) : ℝ := hi * max ξ 0 - lo * max (-ξ) 0

/-- The law of `Y`: `ξ` from `projLaw`, and the index uniform, naming the interval `[lo j, hi j]`. -/
def excessLaw (n : ℕ) (B : ℝ) (I : Type) [Fintype I] [MeasurableSpace I] (lo hi : I → ℝ) : Measure ℝ :=
  ((projLaw n B).prod (unif I)).map fun p => excess (lo p.2) (hi p.2) p.1

/-- **The direction is forced.** Under a Haar rotation, every unit vector is carried to a uniform one. -/
def ForcedDirection : Prop := ∀ (n : ℕ) (T : Type) [MeasurableSpace T] (τ : Measure T) [IsProbabilityMeasure τ]
  (rot : T → (Vec n ≃ₗᵢ[ℝ] Vec n)), Haar τ rot → Measurable (fun p : T × Vec n => rot p.1 p.2) →
  ∀ u : Vec n, ‖u‖ = 1 → τ.map (fun t => rot t u) = sphereLaw n

/-- **One cheater's score is forced.** For any committed unit direction `â`, key vector `k` with `‖k‖ = B` and index
`e`, the pair `(ξ, j) = (-⟨k, O â⟩, e + s)` under a Haar rotation `O` and a uniform shift `s` has the law of
`projLaw` and a uniform index, independent. -/
def ForcedScore : Prop := ∀ (n : ℕ) (T : Type) [MeasurableSpace T] (τ : Measure T) [IsProbabilityMeasure τ]
  (rot : T → (Vec (n + 1) ≃ₗᵢ[ℝ] Vec (n + 1))) (I : Type) [Fintype I] [Nonempty I] [AddCommGroup I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (dir key : Vec (n + 1)) (B : ℝ) (e : I),
  Haar τ rot → Measurable (fun p : T × Vec (n + 1) => rot p.1 p.2) → ‖dir‖ = 1 → ‖key‖ = B → 0 ≤ B →
  (τ.prod (unif I)).map (fun p => (-⟪key, rot p.1 dir⟫, e + p.2)) = (projLaw n B).prod (unif I)

/-- **The score is linear in the radius.** If a score `s` meets the relation `|s + B²/2 - β ρ ξ| ≤ ε` for a radius `ρ`
in `[q_j, q_{j+1}]` with `q_j ≥ 0` and `β ≥ 0`, then `-B²/2 - ε - β Y(-ξ) ≤ s ≤ -B²/2 + ε + β Y(ξ)`. -/
def Relation : Prop := ∀ (B ε β ρ lo hi ξ s : ℝ), 0 ≤ β → 0 ≤ lo → lo ≤ ρ → ρ ≤ hi →
  |s + B ^ 2 / 2 - β * ρ * ξ| ≤ ε →
  -B ^ 2 / 2 - ε - β * excess lo hi (-ξ) ≤ s ∧ s ≤ -B ^ 2 / 2 + ε + β * excess lo hi ξ

/-- **The mean of `Y` is not negative**, and `Y` is bounded, for ends `0 ≤ q_j ≤ q_{j+1}`. -/
def ExcessMean : Prop := ∀ (n : ℕ) (B : ℝ) (I : Type) [Fintype I] [Nonempty I] [MeasurableSpace I]
  [MeasurableSingletonClass I] (lo hi : I → ℝ), 0 ≤ B → (∀ j, 0 ≤ lo j ∧ lo j ≤ hi j) →
  IsProbabilityMeasure (excessLaw n B I lo hi) ∧ 0 ≤ ∫ y, y ∂excessLaw n B I lo hi ∧
  ∀ᵐ y ∂excessLaw n B I lo hi, |y| ≤ B * ∑ j, hi j

/-- **The radius at the top (Jensen).** For independent bounded `Y_i` with means at least zero, constants `c_i`, and
weights `β_i ∈ [0, β_max]`, every convex increasing `f` has `E f(Σ_i (c_i + β_i Y_i)) ≤ E f(Σ_i (c_i + β_max Y_i))`. -/
def TopRadius : Prop := ∀ (m : ℕ) (μ : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (c β : Fin m → ℝ)
  (βmax b : ℝ) (f : ℝ → ℝ), (∀ i, ∀ᵐ y ∂μ i, |y| ≤ b) → (∀ i, 0 ≤ ∫ y, y ∂μ i) → (∀ i, 0 ≤ β i ∧ β i ≤ βmax) →
  ConvexOn ℝ Set.univ f → Monotone f →
  ∫ y, f (∑ i, (c i + β i * y i)) ∂Measure.pi μ ≤ ∫ y, f (∑ i, (c i + βmax * y i)) ∂Measure.pi μ

/-- **Lemma 3 (the cheaters' scores).** Fix, before the coin, each of `m` cheaters' unit direction, key vector of length
`B`, index and weight `β_i ∈ [0, β_max]`. Each cheater's coin is an independent pair of a Haar rotation and a uniform
shift. Then for every convex increasing `f` the mean of `f` at the cheaters' largest total `a⁺ = Σ_i (-B²/2 + ε + β_i Y_i)`
is at most its mean with every weight at `β_max` and the `Y_i` independent with the law `excessLaw`; and for every
convex decreasing `f` the same holds for the least total `a⁻ = Σ_i (-B²/2 - ε - β_i Y⁻_i)`. By `Relation`, every total
that the cheaters can prove lies in `[a⁻, a⁺]`. -/
def Cheaters : Prop := ∀ (n m : ℕ) (T : Type) [MeasurableSpace T] (τ : Measure T) [IsProbabilityMeasure τ]
  (rot : T → (Vec (n + 1) ≃ₗᵢ[ℝ] Vec (n + 1))) (I : Type) [Fintype I] [Nonempty I] [AddCommGroup I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (lo hi : I → ℝ) (B ε βmax : ℝ) (dir key : Fin m → Vec (n + 1))
  (idx : Fin m → I) (β : Fin m → ℝ) (f : ℝ → ℝ),
  Haar τ rot → Measurable (fun p : T × Vec (n + 1) => rot p.1 p.2) → 0 ≤ B → (∀ j, 0 ≤ lo j ∧ lo j ≤ hi j) →
  (∀ i, ‖dir i‖ = 1 ∧ ‖key i‖ = B) → (∀ i, 0 ≤ β i ∧ β i ≤ βmax) → ConvexOn ℝ Set.univ f →
  (Monotone f →
    ∫ t, f (∑ i, (-B ^ 2 / 2 + ε + β i * excess (lo (idx i + (t i).2)) (hi (idx i + (t i).2))
        (-⟪key i, rot (t i).1 (dir i)⟫))) ∂Measure.pi (fun _ : Fin m => τ.prod (unif I)) ≤
      ∫ y, f (∑ i, (-B ^ 2 / 2 + ε + βmax * y i)) ∂Measure.pi (fun _ : Fin m => excessLaw n B I lo hi)) ∧
  (Antitone f →
    ∫ t, f (∑ i, (-B ^ 2 / 2 - ε - β i * excess (lo (idx i + (t i).2)) (hi (idx i + (t i).2))
        ⟪key i, rot (t i).1 (dir i)⟫)) ∂Measure.pi (fun _ : Fin m => τ.prod (unif I)) ≤
      ∫ y, f (∑ i, (-B ^ 2 / 2 - ε - βmax * y i)) ∂Measure.pi (fun _ : Fin m => excessLaw n B I lo hi))

end Glaze
