import Pingo.Robust.Statement.Responses
import Pingo.Robust.Statement.Owner

/-! # Robust Pingo: the test of the image over a local ring (Lemma I), and the cheaters' turned sum

The test of the image runs over the field `𝔼` and over a Galois ring `𝔾` with a residue field of `2¹³⁰` elements. The claims hold for each finite local ring `R` with residue field `k`, at places that are units
with differences that are units.
* `RingSound` (Lemma O (a)) and `Imaged` (the step of Lemma R (d)) are the two steps of chance in part (a), which serves progress. Over the Galois ring they have content for `q` well under `2¹³⁰`, and not at the cap `2¹⁸⁰`.
  `RingTrue` gives three identities that an honest run needs, and no run is stated.
* `RingBlinds` is Lemma B over `R`. It is the only step stated of part (b), which Theorem 1 reads.
* `TurnedSum` gives the mean and the variance of the squared norm of the turned sum, as bounds, with a level for each cheater.

**Limits.** Those of `Statement/Owner` and `Responses`. The key (`I_i`, `F_i`, `φ`, `t`) does not occur, all parties read one `dl`, one list of sketches and one `g'` for each party, the summary `sm` stands for its input and `ϑ` has an
oracle of its own, where section 7 of proofs/pingo-robust.md takes both from one call, and only the sum of the contributions is bound. Left out are the
simulator over `R`, tests with no showing over `R`, that `ϑ` is a unit, key generation and the link from a certificate to `2 f + 1` honest passes. In
`TurnedSum`
the vectors are fixed before uniform and independent exponents and meet (N4) and (N5) as premises, and the independence of the steered sum and of `c` is left out. No claim joins these steps. -/
noncomputable section
namespace Pingo.Robust
open Classical Function Finset Common Seeds
open scoped Polynomial ENNReal

/-- Places in a ring. -/
structure Spots (n : ℕ) (R : Type) [CommRing R] where
  x : Fin n → Rˣ
  apart : ∀ i j, i ≠ j → IsUnit ((x i : R) - x j)
/-- One over the size of the residue field. -/
def perResidue (R : Type) [CommRing R] [IsLocalRing R] : ℝ := (Nat.card (IsLocalRing.ResidueField R) : ℝ)⁻¹
/-- The polynomial `Σ φ_U x_U` of a list of pieces. -/
def Spots.poly {n d : ℕ} {R : Type} [CommRing R] (π : Spots n R) (p : Sets n d → R) : R[X] :=
  ∑ U, Polynomial.C (p U) * ∏ u ∈ U.1, (1 - Polynomial.C ((π.x u)⁻¹ : Rˣ).val * Polynomial.X)

/-- **Lemma B over `R`.** A value known to an honest `p` is uniform among the polynomials of degree at most `d` with its values at the corrupt places. The ring need not be local. -/
def RingBlinds : Prop := ∀ (n d : ℕ) (R : Type) [CommRing R] [Fintype R] (π : Spots n R) (C : Finset (Fin n)) (p : Fin n) (known : Sets n d → R),
  p ∉ C → #C ≤ d → d + 2 ≤ n → let at' (t : Sets n d → R) := π.poly fun U => if p ∈ U.1 then 0 else t U
  (unif (Sets n d → R)).map (fun t (k : Fin (d + 1)) => (at' fun U => if C ⊆ U.1 then t U else known U).coeff k) =
    given (unif (Fin (d + 1) → R)) fun a => ∀ j ∈ C, ∑ k, a k * (π.x j : R) ^ k.val = (at' known).eval (π.x j : R)

/-- **Three identities over `R`.** The points of a value lie on a polynomial of degree at most `d` and read no set with their place, true points pass on what the owner of a zero value sends, and a true contribution
with true sketches and cover gives zero. -/
def RingTrue : Prop := ∀ (n d : ℕ) (R ι : Type) [CommRing R] [Fintype ι] (π : Spots n R),
  (∀ p : Sets n d → R, (π.poly p).degree ≤ d ∧ (π.poly p).eval 0 = value p ∧
    ∀ j p', (∀ U : Sets n d, j ∉ U.1 → p U = p' U) → (π.poly p).eval (π.x j : R) = (π.poly p').eval (π.x j : R)) ∧
  (∀ (Δ Γ : R[X]) (χ : R), Δ.degree ≤ d → Γ.degree ≤ d → Δ.eval 0 = 0 → ∀ j, ∑ k : Fin d, (Polynomial.C χ * Δ + Γ).coeff (k + 1) * (π.x j : R) ^ (k.val + 1) =
    χ * Δ.eval (π.x j : R) + Γ.eval (π.x j : R) - Γ.eval 0) ∧
  ∀ (M : Fin n → Fin n → ι → R) (r : Fin n → Fin n → R) (ω : ι → R) (c ϑ : R) (i : Fin n),
    ∑ t, ω t * (-pads univ M i) t + pads univ ((fun j l => ∑ t, ω t * M j l t - r j l) + r) i + ϑ * (c - c) = 0

/-- **Lemma O (a) over `R`**, for uniform answers of the oracle. -/
def RingSound : Prop := ∀ (n d : ℕ) (W R : Type) [CommRing R] [IsLocalRing R] [Fintype R] (π : Spots n R) (Δ Γ : W → R[X])
  (A : Prog (W × R) (fun _ => R) (W × R × (Fin d → R))) (q : ℕ), (∀ w, (Δ w).degree ≤ d ∧ (Γ w).degree ≤ d) → Law.Calls (fun _ => true) A q →
  (Env.random fun _ => unif R).Pr (do
    let (w, g, a) ← A; let χ ← call (w, g)
    pure ((Δ w).eval 0 ≠ 0 ∧ d + 1 ≤ #{j | ∑ k, a k * (π.x j : R) ^ (k.val + 1) = χ * (Δ w).eval (π.x j : R) + (Γ w).eval (π.x j : R) - g})) ≤
    (q + 1) * perResidue R

/-- **The contributions add up.** A label `dl` fixes for each party its contribution less what it has published (`gap`), the value of its cover, the masks of sketches and the other terms of `a₀`. The weights are
common to all parties, and each pair has one sketch. All values are zero beside a false sum with chance at most `(q + N + 1)/|k|`. -/
def Imaged : Prop := ∀ (V R ι : Type) [CommRing R] [IsLocalRing R] [Fintype R] [Fintype ι] (N : ℕ) (gap : V → Fin N → ι → R) (cover : V → Fin N → R)
  (sketch : V → Fin N → Fin N → R) (sent : V → (ι → R) → Fin N → R)
  (A : Prog (V ⊕ V × Fin N × R × R) (Two (fun _ => ι → R) fun _ => R) (V × (Fin N → Fin N → R) × (Fin N → R))) (q : ℕ), Law.Calls (fun _ => true) A q →
  (Env.random (R := Two (fun _ => ι → R) fun _ => R) fun | .inl _ => unif _ | .inr _ => unif R).Pr (do
    let (v, ψ, g) ← A; let ω ← call (R := Two (fun _ => ι → R) fun _ => R) (.inl v)
    let ϑ ← each N fun i => call (R := Two (fun _ => ι → R) fun _ => R) (.inr (v, i, g i, sent v ω i + pads univ ψ i))
    pure ((∀ i, ∑ t, ω t * gap v i t + pads univ (ψ + sketch v) i + ϑ i * (cover v i - g i) = 0) ∧ ∑ i, gap v i ≠ 0)) ≤ (q + N + 1) * perResidue R

/-- `G(ζ)` at the root with the number `r`. -/
def spectrum (e : Vec 6 ℝ) (r : Fin 256) : ℝ := (∑ l : Fin 6, ‖Glaze.value (fun k => e (finProdFinEquiv (l, k))) r‖ ^ 2) / 256
/-- **The moments of the turned sum.** Let `j` vectors meet (N4) and (N5) at levels of their own, the second over the first 128 roots, one of each conjugate
pair. Under independent uniform exponents their turned
sum has a squared norm with a mean of at most `Σ ν₂` and a variance of at most `4 Σ √(ν₄ ν₄')` over ordered pairs, which is `4 j (j - 1) ν₄` at one level. -/
def TurnedSum : Prop := ∀ (j : ℕ) (e : Fin j → Vec 6 ℝ) (ν₂ ν₄ : Fin j → ℝ), (∀ i, ∑ t, e i t ^ 2 ≤ ν₂ i) →
  (∀ i, ∑ r with r.val < 128, spectrum (e i) r ^ 2 ≤ ν₄ i) →
  let X (a : Fin j → ZMod 512) : ℝ := ∑ t, (∑ i, rot (a i) (e i)) t ^ 2; let m := (∑ a, X a) / 512 ^ j
  m ≤ ∑ i, ν₂ i ∧ (∑ a, (X a - m) ^ 2) / 512 ^ j ≤ 4 * ∑ i, ∑ l ∈ univ.erase i, √(ν₄ i * ν₄ l)

end Pingo.Robust
