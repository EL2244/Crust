import Mathlib
/-! # Short lemmas on obstacles

Each claim is the one step on which an argument in the notes turns. They are statements of algebra, counting and
elementary probability, and none of them models a whole protocol. -/
noncomputable section
namespace Obstacles.Lemmas
open Finset Polynomial MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ## A valve on the response -/

/-- The response `z` plus a matrix of masks `r` times a vector `δ` of check values. -/
def valve {F ι κ : Type} [Field F] [Fintype κ] (z : ι → F) (δ : κ → F) (r : ι → κ → F) : ι → F :=
  fun i => z i + ∑ k, r i k * δ k

/-- If all check values are zero the valve shows the response. Otherwise a uniform mask makes the output uniform,
whatever the response is. Masks keyed by a claim and the product-form test both release through this step. -/
def Valve : Prop :=
  ∀ (F ι κ : Type) [Field F] [Fintype F] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (z : ι → F) (δ : κ → F),
    (δ = 0 → ∀ r, valve z δ r = z) ∧
    (δ ≠ 0 → (PMF.uniformOfFintype (ι → κ → F)).map (valve z δ) = PMF.uniformOfFintype (ι → F))

/-! ## The product-form rejection test -/

/-- The counts of the test: one for each position `j` and each value that the challenge may take there, one that tops
the offsets up to a total, and one for each lag `d`, sign and bit of four. -/
abbrev Count (J D : Type) := (J × SignType) ⊕ Unit ⊕ (D × Bool × Fin 4)

/-- What the rates read. The scores `φ` read nonce and key, the correlations `Γ₀` and `Γ` read the key, and the
offsets `α` may read both. The base `α₀`, the total `Φ`, the cap `cap` and the number `τ` of signs are public. -/
structure Table (J D : Type) where
  (φ α : J → ℝ)
  Γ : D → ℝ
  (Γ₀ α₀ Φ cap : ℝ)
  τ : ℕ

/-- What the offsets add to the rates at the positions that a challenge of `τ` signs selects. -/
def Table.offsets {J D : Type} [Fintype J] (t : Table J D) : ℝ :=
  ∑ j, t.α j - ((Fintype.card J : ℝ) - t.τ) * t.α₀

/-- The rate of each count. -/
def Table.rate {J D : Type} [Fintype J] (t : Table J D) : Count J D → ℝ
  | .inl (j, v) => if v = 0 then t.α j - t.α₀ else t.α j + v * t.φ j
  | .inr (.inl _) => max 0 (t.Φ - t.offsets + t.τ * t.Γ₀ / 2)
  | .inr (.inr (d, up, i)) => 2 ^ (i : ℕ) * (t.cap + if up then t.Γ d else -t.Γ d)

/-- The counts that a challenge `c` with the lags `a` selects. -/
def selected {J D : Type} (c : J → SignType) (a : D → ℤ) : Count J D → Bool
  | .inl (j, v) => v = c j
  | .inr (.inl _) => true
  | .inr (.inr (d, up, i)) => up = decide (0 < a d) ∧ (a d).natAbs.testBit i

/-- The chance that the selected ones among independent Poisson counts of the table's rates sum to zero. -/
def Table.pass {J D : Type} [Fintype J] [Fintype D] (t : Table J D) (c : J → SignType) (a : D → ℤ) : ℝ≥0∞ :=
  Measure.pi (fun k => poissonMeasure (t.rate k).toNNReal) {n | (∑ k, if selected c a k then n k else 0) = 0}

/-- The public rate, which reads the challenge and constants alone. -/
def publicRate {D : Type} [Fintype D] (Φ cap : ℝ) (a : D → ℤ) : ℝ := Real.exp (-Φ - cap * ∑ d, |(a d : ℝ)|)

/-- The log-ratio of the test, in scores and correlations. -/
def Table.θ {J D : Type} [Fintype J] [Fintype D] (t : Table J D) (c : J → SignType) (a : D → ℤ) : ℝ :=
  -∑ j, c j * t.φ j - t.τ * t.Γ₀ / 2 - ∑ d, a d * t.Γ d

/-- Let the offsets cover the base and the scores, let the cap cover the correlations, and take a challenge of `τ` signs
with lags of at most 15. A pass has at most the public rate times `exp θ`, and exactly this where `Φ + τ Γ₀ / 2` covers the
offsets. The counts are independent and have no cut. That `θ` is the log-ratio of two Gaussian weights, for the lags of
`c c*`, and how often the total covers the offsets, are outside the statement. -/
def ProductForm : Prop :=
  ∀ (J D : Type) [Fintype J] [Fintype D] (t : Table J D) (c : J → SignType) (a : D → ℤ),
    (∀ j, max t.α₀ |t.φ j| ≤ t.α j) → (∀ d, |t.Γ d| ≤ t.cap) → #{j | c j ≠ 0} = t.τ → (∀ d, |a d| ≤ 15) →
    t.pass c a ≤ ENNReal.ofReal (publicRate t.Φ t.cap a * Real.exp (t.θ c a)) ∧
    (t.offsets ≤ t.Φ + t.τ * t.Γ₀ / 2 →
      t.pass c a = ENNReal.ofReal (publicRate t.Φ t.cap a * Real.exp (t.θ c a)))

/-! ## A secret choice among challenges -/

/-- The chance that a signer with nonce `y`, drawn from `D`, answers the challenge whose shift is `v k`. -/
def pick {G J : Type} [AddCommGroup G] (D : PMF G) (v : J → G) (M : ℝ≥0∞) (y : G) (k : J) : ℝ≥0∞ :=
  D (y + v k) / (M * D y)

/-- Where the weights of all shifts add up to at most `M * D y`, the chances of `pick` add up to at most one, so the rule
can be run. The joint mass of the index `k` and the response `z = y + v k`, for a nonce `y` of positive mass, is then `D z / M`, which is free of the shifts
and so of the key. The excess of the weights over `M * D y`, also at points `y` of mass zero, is the error of the rule: it is not bounded here,
and it depends on the key. -/
def SecretChoice : Prop :=
  ∀ (G J : Type) [AddCommGroup G] [Fintype J] (D : PMF G) (v : J → G) (M : ℝ≥0∞), M ≠ 0 → M ≠ ⊤ →
    (∀ y, D y ≠ 0 → ∑ k, D (y + v k) ≤ M * D y → ∑ k, pick D v M y k ≤ 1) ∧
    ∀ k z, D (z - v k) ≠ 0 → D (z - v k) * pick D v M (z - v k) k = D z / M

/-! ## Dropping a silent signer -/

/-- Parties in `F` answer the challenge `c`, and a further party with commitment `wj` stays silent. The sum of the answers
meets the verification equation for the full commitment, up to the term `∑ (y' i + c s₂ i)`, under the key `t_F - c⁻¹ wj`.
The claim does not bound the size of that term, and it takes `c` to be a unit of the ring. -/
def DropSilent : Prop :=
  ∀ (R N G ι : Type) [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup G] [Module R G]
    (A : N →ₗ[R] G) (F : Finset ι) (c : Rˣ) (y s₁ : ι → N) (y' s₂ : ι → G) (wj : G),
    let w := fun i => A (y i) + y' i
    let t := fun i => A (s₁ i) + s₂ i
    let z := fun i => y i + (c : R) • s₁ i
    A (∑ i ∈ F, z i) - (c : R) • (∑ i ∈ F, t i - ((c⁻¹ : Rˣ) : R) • wj) =
      (∑ i ∈ F, w i + wj) - ∑ i ∈ F, (y' i + (c : R) • s₂ i)

/-! ## Counting over quorums -/

/-- A certificate names a set `S` of at least `T` parties, while voters `V` and corrupt parties `C` together number
fewer than `T`. If `S` leaves out `o` corrupt parties, it names at least `o + 1` honest parties that did not vote. -/
def OmittedForcesForged : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (S V C : Finset ι) (T : ℕ), T ≤ S.card → (V ∪ C).card < T →
    (C \ S).card + 1 ≤ (S \ (V ∪ C)).card

/-- Among `N` parties let `E` be a set of more than `f` whose keys were erased unread. Every quorum of `N - f` signers
holds one of them. The claim is a bare intersection of sets; that the common member's signature was made before its
erasure is how a protocol reads it. -/
def ErasedMeetsQuorum : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E Q : Finset ι) (f : ℕ), f < E.card →
    Fintype.card ι ≤ Q.card + f → (E ∩ Q).Nonempty

/-! ## How many values fit on one polynomial -/

section packing
variable {F : Type} [Field F]

/-- The values at `pts` of a polynomial of degree at most `D` fix its value at `a`. -/
def Determined (pts : Finset F) (D : ℕ) (a : F) : Prop :=
  ∀ p q : F[X], p.natDegree ≤ D → q.natDegree ≤ D → (∀ x ∈ pts, p.eval x = q.eval x) → p.eval a = q.eval a

open Classical in
/-- The values at `pts`, of which up to `e` are false, still fix the value at `a`. -/
def Corrected (pts : Finset F) (D e : ℕ) (a : F) : Prop :=
  ∀ (p q : F[X]) (w : F → F), p.natDegree ≤ D → q.natDegree ≤ D →
    (pts.filter fun x => p.eval x ≠ w x).card ≤ e → (pts.filter fun x => q.eval x ≠ w x).card ≤ e →
    p.eval a = q.eval a

/-- The shares at `corrupt` of a polynomial of degree at most `d` fit every choice of secrets at `slots`. -/
def Private (corrupt slots : Finset F) (d : ℕ) : Prop :=
  ∀ (p : F[X]) (s : F → F), p.natDegree ≤ d →
    ∃ q : F[X], q.natDegree ≤ d ∧ (∀ x ∈ corrupt, q.eval x = p.eval x) ∧ ∀ a ∈ slots, q.eval a = s a
end packing

/-- The three thresholds are exact: `D + 1` points to open, `D + 2e + 1` to correct `e` errors, and degree `f + k - 1`
to hide `k` secrets from `f` parties. -/
def Thresholds : Prop :=
  ∀ (F : Type) [Field F] (pts slots : Finset F) (D e : ℕ) (a : F), Disjoint pts slots → a ∈ slots →
    (Determined pts D a ↔ D + 1 ≤ pts.card) ∧ (Corrected pts D e a ↔ D + 2 * e + 1 ≤ pts.card) ∧
    (Private pts slots D ↔ pts.card + slots.card ≤ D + 1)

/-- Let `k` secrets lie on one polynomial of degree `d`, hidden from any `f` of `N` parties, and let a product of two such
hidden sharings, masked by a random sharing of its degree, be opened. The model takes that product to be an arbitrary
polynomial of degree `2d`; the statement has no product and no mask.
Opening it from all parties needs `2k ≤ N - 2f + 1`, from any `N - f` parties `2k ≤ N - 3f + 1`, and through `f` false values
`2k ≤ N - 4f + 1`. The bound is for a product of two packed hidden sharings. A hidden sharing times a public packed vector has
a lower degree and escapes it, and so do products of sharings of degree `f` that are packed only in the message. -/
def Packing : Prop :=
  ∀ (F : Type) [Field F] (pts slots : Finset F) (d f : ℕ) (a : F), Disjoint pts slots → a ∈ slots → f ≤ pts.card →
    (∀ C ⊆ pts, C.card = f → Private C slots d) →
    (Determined pts (2 * d) a → 2 * slots.card + 2 * f ≤ pts.card + 1) ∧
    ((∀ L ⊆ pts, L.card + f = pts.card → Determined L (2 * d) a) → 2 * slots.card + 3 * f ≤ pts.card + 1) ∧
    (Corrected pts (2 * d) f a → 2 * slots.card + 4 * f ≤ pts.card + 1)

/-! ## Strong unforgeability with no preprocessing -/

/-- The step of the argument that strong unforgeability, in the sense of Bellare, Tessaro and Zhu (a strong verifier accepts
at most one signature for each key and leader request), needs unique signatures when there is no preprocessing. A message
`m` here stands for a leader request, `honest m σ` says that an honest run on `m` can output `σ`, each request has such an output, each such output passes the
ordinary verifier, and the strong verifier
accepts honest outputs and at most one string for each request. Then each accepted string is the honest output and passes
the ordinary verifier, so signing by an honest run and verifying by the strong verifier is a scheme with unique
signatures. Keys, preprocessing and the forgery game are outside this statement; hedged ML-DSA, whose honest runs give
many signatures, does not meet its premises. -/
def StrongNeedsUnique : Prop :=
  ∀ (Msg Sig : Type) (honest verify strong : Msg → Sig → Prop),
    (∀ m, ∃ σ, honest m σ) → (∀ m σ, honest m σ → verify m σ ∧ strong m σ) →
    (∀ m σ σ', strong m σ → strong m σ' → σ = σ') →
    ∀ m σ, strong m σ → honest m σ ∧ verify m σ ∧ ∀ σ', honest m σ' → σ' = σ

end Obstacles.Lemmas
