import LowerBounds.Joint.Statement.Votes

/-!
# The sharing that local pieces induce, and exact decoding

Statements only; `LowerBounds.Joint.Main` proves each claim.

* `ClaimInducedParts`, `ClaimInducedSum`: under any test, short local pieces define shifts that their holders learn. These are
  short, and they sum to the key less a part that the responses show.
* `ClaimHiddenVectors`: a sharing with short parts needs order `log N` hidden vectors; the count speaks only for `N` far above `T`.
* `ClaimDecodableMasks`, `ClaimMaskEntropy`: openings that decode exactly cannot carry local noise, and statistical hiding of
  independent values needs as much shared entropy as they hold.
-/

noncomputable section
open Finset Matrix

namespace LowerBounds.Joint

/-- **Induced parts are short.** Before the test the challenge `c` and the pieces `x i` are independent, and piece `i` is
sub-Gaussian with covariance `S i`, whose inverse is `R i`. A test that may read everything accepts with chance `acc`, and `p` is
the pass rate. Let `s i` solve the normal equations of least squares on `x i + C s i` over passes, so that party `i` estimates it
from its own pieces and the challenges. Then the squared lengths of the shifts `C s i`, in deviations of the pieces and in the
mean over passes, sum to at most `2 ln(1/p)`. At the standard's width this allows a part some 850 times longer than the key
(`850/T` in the mean at equal widths), so it excludes no split of the key; it says that the parts cannot wrap modulo `q`. -/
def ClaimInducedParts : Prop :=
  ∀ {ι Ch : Type} [Fintype ι] [DecidableEq ι] [Fintype Ch] {X : ι → Type} [∀ i, Fintype (X i)] {n d : ℕ} (P : Inputs X)
    (pc : Ch → ℝ) (x : ∀ i, X i → Fin n → ℝ) (S R : ι → Matrix (Fin n) (Fin n) ℝ) (C : Ch → Matrix (Fin n) (Fin d) ℝ)
    (acc : Ch → (∀ i, X i) → ℝ) (s : ι → Fin d → ℝ) (p : ℝ), IsProb pc → (∀ c ω, 0 ≤ acc c ω ∧ acc c ω ≤ 1) →
    p = ∑ c, pc c * P.mean (acc c) → 0 < p → (∀ i, (R i)ᵀ = R i ∧ S i * R i = 1) →
    (∀ i θ, ∑ v, P.p i v * Real.exp (θ ⬝ᵥ x i v) ≤ Real.exp (θ ⬝ᵥ S i *ᵥ θ / 2)) →
    (∀ i u, ∑ c, pc c * P.mean (fun ω => acc c ω * (C c *ᵥ u ⬝ᵥ R i *ᵥ (x i (ω i) + C c *ᵥ s i))) = 0) →
    (∑ i, ∑ c, pc c * P.mean fun ω => acc c ω * (C c *ᵥ s i ⬝ᵥ R i *ᵥ C c *ᵥ s i)) / p ≤ 2 * Real.log (1 / p)

/-- **Induced parts sum to the key less a part that the responses show.** Let the response be the sum of the pieces and `C key`,
and let each `R i` commute with the challenge, `R i C = C (D i)` for an invertible `D i`, as for covariances that are scalar on
each block. Then `key - ∑ s i` solves the normal equations of least squares on the response. The key cancels in these equations, so they
do not make that part small. Where the equations have one solution, everyone who sees responses and challenges estimates it. If
`Cᵀ` times the response has mean 0 over passes, and no `u ≠ 0` has `C u = 0` in mean square over passes, the parts sum to the key. -/
def ClaimInducedSum : Prop :=
  ∀ {ι Ch : Type} [Fintype ι] [DecidableEq ι] [Fintype Ch] {X : ι → Type} [∀ i, Fintype (X i)] {n d : ℕ} (P : Inputs X)
    (pc : Ch → ℝ) (x : ∀ i, X i → Fin n → ℝ) (R : ι → Matrix (Fin n) (Fin n) ℝ) (D D' : ι → Matrix (Fin d) (Fin d) ℝ)
    (C : Ch → Matrix (Fin n) (Fin d) ℝ) (acc : Ch → (∀ i, X i) → ℝ) (s : ι → Fin d → ℝ) (key : Fin d → ℝ),
    (∀ i, (R i)ᵀ = R i ∧ D i * D' i = 1 ∧ ∀ c, R i * C c = C c * D i) →
    (∀ i u, ∑ c, pc c * P.mean (fun ω => acc c ω * (C c *ᵥ u ⬝ᵥ R i *ᵥ (x i (ω i) + C c *ᵥ s i))) = 0) →
    (∀ u, ∑ c, pc c * P.mean (fun ω => acc c ω *
      (C c *ᵥ u ⬝ᵥ ((∑ i, x i (ω i) + C c *ᵥ key) - C c *ᵥ (key - ∑ i, s i)))) = 0) ∧
    ((∀ u, ∑ c, pc c * P.mean (fun ω => acc c ω * (C c *ᵥ u ⬝ᵥ (∑ i, x i (ω i) + C c *ᵥ key))) = 0) →
      (∀ u, ∑ c, pc c * P.mean (fun ω => acc c ω * (C c *ᵥ u ⬝ᵥ C c *ᵥ u)) = 0 → u = 0) → ∑ i, s i = key)

/-- **Hidden vectors.** Read jointly Gaussian vectors as vectors of a space of dimension `M`. The key is `a`, party `i` knows the
subspace `P i`, every `T` parties hold parts that sum to the key, with squared lengths of sum at most `T F`, and the key is at
distance at least 1 from what any `T - 1` parties know. Then `C(N, T - 1) ≤ (1 + 2 √(T F))^(M - 1)`. -/
def ClaimHiddenVectors : Prop :=
  ∀ {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
    (T : ℕ) (F : ℝ) (a : E) (P : ι → Submodule ℝ E) (v : Finset ι → ι → E), 1 ≤ T → 0 < F →
    (∀ S : Finset ι, #S = T → (∀ i ∈ S, v S i ∈ P i) ∧ ∑ i ∈ S, v S i = a ∧ ∑ i ∈ S, ‖v S i‖ ^ 2 ≤ T * F) →
    (∀ J : Finset ι, #J = T - 1 → ∀ y ∈ ⨆ i ∈ J, P i, 1 ≤ ‖a - y‖) →
    ((Fintype.card ι).choose (T - 1) : ℝ) ≤ (1 + 2 * √(T * F)) ^ (Module.finrank ℝ E - 1)

open Classical in
/-- **Decodable openings fix their masks.** Fix the view of a coalition, and let the masks `ρ j` be independent given it; the view
enters through this premise only. Let `lam i ≠ 0`, as for a word of the dual code that meets party `i`. The masks pass the
check `lam` no more often than mask `i` takes its likeliest value. -/
def ClaimDecodableMasks : Prop :=
  ∀ {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] {X : ι → Type} [∀ i, Fintype (X i)] (P : Inputs X)
    (ρ : ∀ j, X j → F) (lam : ι → F) (i : ι) (ε : ℝ), lam i ≠ 0 → (∀ t, ∑ v with ρ i v = t, P.p i v ≤ ε) →
    P.mean (fun ω => if ∑ j, lam j * ρ j (ω j) = 0 then 1 else 0) ≤ ε

open Classical in
/-- **Masks need entropy.** Let the secret values `x k` be uniform on a finite group and the masks `ρ r` independent of the key
`k`. What the opened value `x + ρ` tells on the key is `log₂|G|` less the entropy of the mask. For `m` values take `G = 𝔽^m`.
A secret that is not uniform is not covered. -/
def ClaimMaskEntropy : Prop :=
  ∀ {K R G : Type} [Fintype K] [Fintype R] [AddCommGroup G] [Fintype G] (pk : K → ℝ) (pr : R → ℝ) (x : K → G) (ρ : R → G),
    IsProb pk → IsProb pr → (∀ g, ∑ k with x k = g, pk k = 1 / Fintype.card G) →
    let w (ω : K × R) : ℝ := pk ω.1 * pr ω.2
    condEnt w (fun _ => ()) (fun ω => x ω.1 + ρ ω.2) - condEnt w Prod.fst (fun ω => x ω.1 + ρ ω.2) =
      Real.logb 2 (Fintype.card G) - condEnt w Prod.fst fun ω => ρ ω.2

end LowerBounds.Joint
