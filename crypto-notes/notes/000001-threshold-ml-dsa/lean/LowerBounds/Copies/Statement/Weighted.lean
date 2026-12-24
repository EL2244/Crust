import LowerBounds.Copies.Statement.Budget
/-! # Sessions of different sizes share one budget by weight

A session with more honest signers hides the key under more noise, so it leaks less. Give each attempt a public weight
`a ≤ 1`, fixed before its challenge, such that the hidden nonce has mean square at most `v / a`. If `S` parties sign, each
with an independent centred piece of mean square `T v / S`, and `h` of them are honest, the weight is `S / (T h)`. A session of `T` parties with
one honest party weighs 1. In the model the last honest process to respond draws the sum of the honest pieces, so the
processes are recoded parties, as in `Budget`. Gaussian pieces must be cut, since the bound on size holds on the support.

The attacker takes the weighted mean of `c* x` over all responses that it has seen. It holds the key once the weights sum
to the number `Q` of `LowerBounds.Leak`, with the same bound. -/
noncomputable section
namespace LowerBounds.Copies
open Classical Finset Common LowerBounds.Leak
open scoped ENNReal NNReal
variable {Ω K ι W St In Out : Type} {ℓ : ℕ}

/-- The responses that the attacker has seen, each with the weight `w o` that it reads from the output `o` of that step. -/
def weighed (w : Out → ℝ≥0) (h : List (Seen Out ℓ)) : List (ℝ≥0 × Poly × Vec ℓ ℤ) :=
  h.filterMap fun o => o.2.map fun p => (w o.1, p)

/-- The sum of the weights. -/
def total (L : List (ℝ≥0 × Poly × Vec ℓ ℤ)) : ℝ≥0 := (L.map Prod.fst).sum

/-- The weighted mean of `c* x / τ`, rounded in each coefficient. -/
def weightedMean (τ : ℕ) (L : List (ℝ≥0 × Poly × Vec ℓ ℤ)) : Vec ℓ ℤ := fun i =>
  round ((L.map fun p => (p.1 : ℝ) * (scale (conj p.2.1) p.2.2 i : ℤ)).sum / (τ * total L : ℝ))

namespace Capped
variable (S : Capped Ω K ι St In Out ℓ) (w : Out → ℝ≥0)

/-- The class: fair challenges of weight `τ` and a key of size at most `η`. In an attempt of weight `a` the hidden nonce has
size at most `B / a`, and its coefficients have mean square at most `v / a`, given the past and the weight. -/
structure Weighted (τ : ℕ) (v : ℝ≥0) (η B : ℕ) : Prop where
  pos : 0 < τ ∧ 0 < v
  fair : Fair S.chal ∧ ∀ c ∈ S.chal.support, c ∈ Ball τ
  key : ∀ ω, size (S.key ω) ≤ η
  weight : ∀ o, w o ≤ 1
  nonce : ∀ t st m, ∀ r ∈ (S.code.act t st m).support, ∀ y ∈ r.2.2, w r.2.1 * size y ≤ B
  square : ∀ t st m k a, mean (S.code.act t st m)
      (fun r => if w r.2.1 = a then r.2.2.elim 0 fun y => .ofReal (a * (y k : ℝ) ^ 2) else 0) ≤
    v * (S.code.act t st m).toOuterMeasure {r | w r.2.1 = a ∧ r.2.2.isSome}

/-- The total weight of the responses of process `i`. -/
def spent (i : ι) (h : List (Seen Out ℓ)) : ℝ≥0 :=
  (h.mapIdx fun t o => if S.who t = i ∧ o.2.isSome then w o.1 else 0).sum

/-- The number of responses of process `i` whose output meets `P`. -/
def answersIn (P : Out → Prop) (i : ι) (h : List (Seen Out ℓ)) : ℕ :=
  (h.mapIdx fun t o => if S.who t = i ∧ o.2.isSome ∧ P o.1 then 1 else 0).sum

variable (π : Worlds ι W) (B : K → W → List (Option (Seen Out ℓ)) → In) (quiet : In) (n : ℕ)

/-- All that is seen when the world of `i` is played alone. -/
def loneSeen (i : ι) : PMF (List (Seen Out ℓ)) := (S.play (fun k => π.alone S.who (B k) quiet i) n).map Prod.snd

/-- The chance that the weighted mean in the run of all worlds is the key. -/
def winWeighted (τ : ℕ) : ℝ≥0∞ := (S.together π B n).toOuterMeasure {z | weightedMean τ (weighed w z.2) = z.1}
end Capped

/-- **A total weight of `Q` gives the key**, under any attacker. -/
def WeightedRecovery : Prop :=
  ∀ (Ω K ι St In Out : Type) (ℓ τ Q n η B : ℕ) (v : ℝ≥0) (S : Capped Ω K ι St In Out ℓ) (w : Out → ℝ≥0)
    (A : K → List (Seen Out ℓ) → In), S.Weighted w τ v η B → 0 < Q →
    (S.play A n).toOuterMeasure {z | Q ≤ total (weighed w z.2) ∧ weightedMean τ (weighed w z.2) ≠ z.1} ≤
      .ofReal (bound ℓ τ Q v η B)

/-- **The shared budget by weight, for sure totals.** Let the numbers `X i` sum to `Q` or more. The attack fails only if
some process gives a weight below `X i`, which is as likely as in its lone run, or if the mean fails. -/
def WeightedSure : Prop :=
  ∀ (Ω K ι W St In Out : Type) [Fintype ι] (ℓ τ Q n η B : ℕ) (v : ℝ≥0) (S : Capped Ω K ι St In Out ℓ) (w : Out → ℝ≥0)
    (π : Worlds ι W) (A : K → W → List (Option (Seen Out ℓ)) → In) (quiet : In) (X : ι → ℝ≥0),
    S.Weighted w τ v η B → 0 < Q → Q ≤ ∑ i, X i →
    1 ≤ S.winWeighted w π A n τ + ∑ i, (S.loneSeen π A quiet n i).toOuterMeasure {h | S.spent w i h < X i} +
      .ofReal (bound ℓ τ Q v η B)

/-- **The shared budget by weight, for mean totals**, each cut at `c`. -/
def WeightedMean : Prop :=
  ∀ (Ω K ι W St In Out : Type) [Fintype ι] (ℓ τ Q n η B : ℕ) (v c : ℝ≥0) (S : Capped Ω K ι St In Out ℓ)
    (w : Out → ℝ≥0) (π : Worlds ι W) (A : K → W → List (Option (Seen Out ℓ)) → In) (quiet : In),
    S.Weighted w τ v η B → 0 < Q →
    ∑ i, mean (S.loneSeen π A quiet n i) (fun h => (min (S.spent w i h) c : ℝ≥0)) ≤
      Q + Fintype.card ι * c * (S.winWeighted w π A n τ + .ofReal (bound ℓ τ Q v η B))

/-- **Groups of any sizes.** Let each output name the shape of its session: the number of signers and the number of honest
ones among them. Let process `i` respond last for a group in a world of its own, which alone completes `X i` sessions of `s i`
signers with `h i` honest (`X i = 0` for the other processes). A safe key has `∑ X i · s i / h i < T Q`. -/
def GroupShares : Prop :=
  ∀ (Ω K ι W St In Out : Type) [Fintype ι] (ℓ τ Q n η B T : ℕ) (v : ℝ≥0) (S : Capped Ω K ι St In Out ℓ)
    (shape : Out → ℕ × ℕ) (π : Worlds ι W) (A : K → W → List (Option (Seen Out ℓ)) → In) (quiet : In) (X s h : ι → ℕ),
    let w : Out → ℝ≥0 := fun o => (shape o).1 / (T * (shape o).2)
    S.Weighted w τ v η B → 0 < Q → 0 < T → (T * Q : ℝ≥0) ≤ ∑ i, (X i * s i / h i : ℝ≥0) →
    1 ≤ S.winWeighted w π A n τ + ∑ i, (S.loneSeen π A quiet n i).toOuterMeasure
      {seen | S.answersIn (shape · = (s i, h i)) i seen < X i} + .ofReal (bound ℓ τ Q v η B)
end LowerBounds.Copies
