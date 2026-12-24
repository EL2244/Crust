import LowerBounds.Reject.Masked.Counts.Statement
/-! # Joint tests under masks: smaller groups, and many challenges for one nonce

The model and its limits are those of `LowerBounds.Reject.Masked.Counts`, but for the single challenge: an opened commitment, the
reference widths 124,000 and 24,500, and a statistical key-free proof against all coalitions of `T - 1`, with an error of
`2^-64` for each pass in squared Hellinger distance with no factor 1/2.

* `AnyRows` and `BestRows`: let the hidden vectors have the deviations 6.3 on `s₁` and 1.41 on `s₂`. Then some set takes at
  least 1.6, 3.6 and 13 attempts at 3 of 5, 7 of 10 and 13 of 19. On the best sharing every set takes at least 1.6, 3.9, 16
  and 44 at these sizes and at 17 of 25. The claims cover this hard pair alone. For all hard pairs
  `LowerBounds.Reject.Masked.Counts` has 27 and 43 at 17 of 25. Independent parts take at least about 1.59, 3.0, 7.9 and 15 at 3,
  7, 13 and 17 signers by the same method (computed outside Lean), so at 3 of 5 the bound shows next to nothing of the
  sharing's price.
* `Pick`: let the test pick one of `I ≥ 1` challenges for a nonce, with the error summed over its choices. A uniform index in
  the data, on which alone the test passes, gives a model with one challenge, the same error and `1 / I` of the passes. So
  the bounds of `LowerBounds.Reject.Masked` hold for `p / I`.
* `PickCounts`: at 17 of 25 and for all hard pairs, some set passes with chance at most `I / 27`, and each set of the best
  sharing with chance at most `I / 43`. These say nothing from `I = 27` and `I = 43` on.

The challenges are in the data, so they are independent of the key and of the pieces. The pick is shown with the pass.
Data, widths, deviations and key are the same for all choices. The number `I` counts each challenge that the test can
name, and not the mean number that a run opens. The claims do not ask that the chances of the choices sum to at most 1,
and the sum of the passes is the chance of a pass only if they do. No example here shows that a pick gains. -/
noncomputable section
namespace LowerBounds.Reject.Masked.Rows
open Finset
open LowerBounds.Reject.Gauss (width65 Hard)
open LowerBounds.Reject.Masked.Counts (Sets miss Sharing Signs Best)
open scoped ENNReal

/-- **All sharings.** If every set of `T` among `N` signs, some set passes with chance at most `10 / k`. -/
def AnyRows : Prop :=
  ∀ (T N k M : ℕ) (D : Type) [MeasurableSpace D] (a : Fin M → ℝ) (ψ : Sets N (T - 1) → Fin M → ℝ)
    (P : Sets N T → Model T 11 256 M D), (T, N, k) ∈ [(3, 5, 16), (7, 10, 36), (13, 19, 130)] → Sharing a ψ →
    (∀ S, Signs a ψ 6.3 1.41 S (P S)) → ∃ S, (P S).pass ≤ 10 / k

/-- **The best sharing.** Each set of `T` among `N` that signs passes with chance at most `10 / k`. -/
def BestRows : Prop :=
  ∀ (T N k M : ℕ) (D : Type) [MeasurableSpace D] (a : Fin M → ℝ) (ψ : Sets N (T - 1) → Fin M → ℝ) (S : Sets N T)
    (P : Model T 11 256 M D), (T, N, k) ∈ [(3, 5, 16), (7, 10, 39), (13, 19, 160), (17, 25, 440)] → Sharing a ψ → Best ψ →
    Signs a ψ 6.3 1.41 S P → P.pass ≤ 10 / k

variable {T R n M I : ℕ} {D ι : Type} [MeasurableSpace D]

/-- One nonce meets `I` challenges. The model `P i` has challenge `i`, and its test is the chance of a pass that picks `i`. All
have the data, widths, deviations and key of `P₀`. -/
def Alike (P₀ : Model T R n M D) (P : Fin I → Model T R n M D) : Prop :=
  ∀ i, (P i).data = P₀.data ∧ (P i).width = P₀.width ∧ (P i).spread = P₀.spread ∧ (P i).key = P₀.key

/-- A key-free proof whose error, summed over the choices, is at most `ε` times the chance of a pass. -/
def KeyFreeSum (P : Fin I → Model T R n M D) (miss : ι → Finset (Fin T)) (lack : ι → Fin M → ℝ) (ε : ℝ) : Prop :=
  ∀ J, ∃ G : Fin I → _, (∀ i, Measurable (G i)) ∧
    ∑ i, (P i).simError (miss J) (lack J) (G i) ≤ ENNReal.ofReal ε * ∑ i, (P i).pass

/-- **Many challenges reduce to one.** The model `Q` has a uniform index `i` beside the data, and there the challenge and the
test of `P i`. -/
def Pick : Prop :=
  ∀ (T R n M I : ℕ) (D ι : Type) [MeasurableSpace D] (P₀ : Model T R n M D) (P : Fin I → Model T R n M D)
    (miss : ι → Finset (Fin T)) (lack : ι → Fin M → ℝ) (τ ε : ℝ), 0 < I → (∀ i, (P i).Ok τ) → Alike P₀ P →
    KeyFreeSum P miss lack ε → ∃ Q : Model T R n M (D × Fin I), Q.Ok τ ∧ Q.width = P₀.width ∧ Q.spread = P₀.spread ∧
      Q.key = P₀.key ∧ KeyFree Q miss lack ε ∧ I * Q.pass = ∑ i, (P i).pass ∧
      Q.data = (I : ℝ≥0∞)⁻¹ • ∑ i, P₀.data.map (fun d => (d, i)) ∧
      ∀ d i, Q.chal (d, i) = (P i).chal d ∧ Q.acc (d, i) = (P i).acc d

/-- The set `S` signs as in `Counts.Signs`, with a pick among `I` challenges. -/
def Picks {N : ℕ} (a : Fin M → ℝ) (ψ : Sets N (T - 1) → Fin M → ℝ) (ρ₁ ρ₂ : ℝ) (S : Sets N T)
    (P : Fin I → Model T 11 256 M D) : Prop :=
  (∃ P₀, Alike P₀ P ∧ P₀.key = a ∧ P₀.width = width65 ∧ ∀ r, P₀.spread r = if r.val < 5 then ρ₁ else ρ₂) ∧
    (∀ i, (P i).Ok 49) ∧ KeyFreeSum P (miss S) ψ (1 / 2 ^ 64)

/-- **The counts with many challenges**, at 17 of 25 and for any hard pair. -/
def PickCounts : Prop :=
  ∀ (M I : ℕ) (D : Type) [MeasurableSpace D] (a : Fin M → ℝ) (ψ : Sets 25 (17 - 1) → Fin M → ℝ) (ρ₁ ρ₂ : ℝ),
    Sharing a ψ → 0 < ρ₁ → 0 < ρ₂ → Hard ρ₂ ρ₁ →
    (∀ P : Sets 25 17 → Fin I → Model 17 11 256 M D, (∀ S, Picks a ψ ρ₁ ρ₂ S (P S)) → ∃ S, ∑ i, (P S i).pass ≤ I / 27) ∧
    (Best ψ → ∀ (S : Sets 25 17) (P : Fin I → Model 17 11 256 M D), Picks a ψ ρ₁ ρ₂ S P → ∑ i, (P i).pass ≤ I / 43)

end LowerBounds.Reject.Masked.Rows
