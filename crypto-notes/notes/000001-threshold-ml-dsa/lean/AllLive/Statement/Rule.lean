import MomentMatching.Statement
import AllLive.Statement.Functions
/-! # The all-live signer: the table as a rule, and the cost of a release

The table of a row is a rule in the sense of `MomentMatching`. The test of a piece keeps the share `1 - γ` of
each score's variance for the pad, and this sharpens the damping in the main term of the masked sum. `Xi` is the bound
so changed, and `Figures` lists what the masked sum asks of a table. -/
noncomputable section
namespace AllLive
open Classical Finset MomentMatching
open scoped ENNReal Matrix

namespace Row
variable (r : Row)
/-- The bound on the length of a shift, in deviations of the nonce. -/
def B : ℝ := r.bnd / 10 ^ 4
/-- The chance to accept at the score `θ`: the entry of the table at the number of edges `j/m - 10` that `θ` reaches. -/
def W (θ : ℝ) : ℝ := min 1 (r.tab.getD (card ((range (20 * r.m + 1)).filter fun j : ℕ => (j : ℝ) / r.m - 10 ≤ θ)) 0 / 2 ^ 63)
/-- The chance that one test accepts, at a standard normal score. -/
def p : ℝ := pr r.W
/-- The share of `B²` that a shift may take. -/
def γ : ℝ := 1 - V₀ / r.V
end Row
/-- The smoothing error of a good matrix, and its factor `e_s`. -/
def εs : ℝ := 1 / 2 ^ 110
def es : ℝ := e1r εs
/-- The integer score lies within this distance of the ideal one. -/
def εθ : ℝ := 1 / 2 ^ 44

section Sharp
variable (γ : ℝ) (h : ℕ) (ε α B : ℝ) (ψ : Rule) {η : ℝ} (E : Env ψ.ψ η) (X : XiData)
/-- `N_r` and `d_r` of the masked sum with the damping `√(γ r/h)`. -/
def sharpN (r : ℕ) : ℝ≥0∞ := n2 (Tr √(γ * r / h) (δf B ψ))
def sharpD (r : ℕ) : ℝ≥0∞ := n2 (Tr √(γ * r / h) fun u => Rf B (pr ψ.ψ) E.ψp u - Rf B (pr ψ.ψ) E.ψm u)
def sharpL : ℝ≥0∞ := ∑ r ∈ Icc 1 h, (h.choose r : ℝ≥0∞) * sharpN γ h B ψ r ^ r
def sharpLD : ℝ≥0∞ :=
  2 * ∑ r ∈ Icc 1 h, (h.choose r : ℝ≥0∞) * ((sharpN γ h B ψ r + sharpD γ h B ψ E r) ^ r - sharpN γ h B ψ r ^ r)
/-- `Ξ(h)`: the bound `XiB` of the masked sum with these terms. The tails keep the damping `√(r/h)`. -/
def Xi : ℝ≥0∞ :=
  let L' := (ENNReal.ofReal (e1r ε) * sharpL γ h B ψ ^ 2 + ENNReal.ofReal (6.1 * ε)) ^ (1 / 2 : ℝ) +
    ENNReal.ofReal √(e1r ε) * (sharpLD γ h B ψ E + 2 * (l1 h ε B ψ E - 1))
  ENNReal.ofReal (α ^ 2 / 2) * expE (ENNReal.ofReal α * Dp h ε B ψ E X (X.y 0)) * L' ^ 2 +
    4 * h * ENNReal.ofReal (e1r ε) * ∑' i, γ1 (Set.Ioi (X.y i)) * gg h ε α B ψ E X (X.y (i + 1))
end Sharp

/-- **Lemma 3 of proofs/all-live.md (sharper damping).** The masked sum holds with `Xi (1 - ϖ²)`. -/
def SharpSum : Prop :=
  ∀ (ι G κ : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [Fintype κ] [DecidableEq κ]
    (Ab : (ι → ℤ) →+ G) (σ : ι → ℝ) (ϖ ε B η α : ℝ) (ψ : Rule) (E : Env ψ.ψ η) (X : XiData)
    (C : Matrix ι ι ℤ) (x : κ → ι → ℝ) (s : ι → ℤ) (o : ι → ℝ) (θ' : κ → (ι → ℤ) → ℝ → ℝ) (w : κ → G),
    Function.Surjective Ab → (∀ k, 0 < σ k) → 0 < ϖ → ϖ < 1 → 0 ≤ ε → ε ≤ 1 / 100 →
    Good Ab (fun k => ϖ / √2 * σ k) ε → 0 < B → 2 ≤ α → 2 ≤ Fintype.card κ → 0 < pr ψ.ψ → D0 B ψ E ≤ 0.4 →
    sharpL (1 - ϖ ^ 2) (Fintype.card κ) B ψ + sharpLD (1 - ϖ ^ 2) (Fintype.card κ) B ψ E / 2 ≤ 1 →
    XiOK (Fintype.card κ) B ψ E X → (∀ i, nsq σ (cR C (x i)) ≤ (1 - ϖ ^ 2) * B ^ 2) →
    (∑ i, x i = fun k => (s k : ℝ) + o k) → (∀ i, NearS σ (cR C (x i)) B η (θ' i)) →
    SR α (lawP Ab σ ψ θ' w (C *ᵥ s)) (lawQ Ab σ (Fintype.card κ) (cR C o) (∑ i, w i + Ab (C *ᵥ s))) ≤
      1 + Xi (1 - ϖ ^ 2) (Fintype.card κ) ε α B ψ E X

/-- What the masked sum of `g` responses asks of the table of a row at the order `α`: the table as a rule, envelopes for
scores known within `εθ`, bounds on the tails, and four conditions on numbers that a script computes. -/
structure Figures (r : Row) (g : ℕ) (α : ℝ) where
  (ψ : Rule) (E : Env ψ.ψ εθ) (X : XiData)
  rule : ψ.ψ = r.W
  rate : 0 < r.p ∧ r.p < 1
  band : D0 r.B ψ E ≤ 0.4
  main : sharpL r.γ g r.B ψ + sharpLD r.γ g r.B ψ E / 2 ≤ 1
  tails : XiOK g r.B ψ E X
  finite : Xi r.γ g εs α r.B ψ E X ≠ ⊤
variable {r : Row} {g : ℕ} {α : ℝ} (F : Figures r g α)
/-- The cost `Ξ(g)` of one released sum. -/
def Figures.release : ℝ := (Xi r.γ g εs α r.B F.ψ F.E F.X).toReal
/-- The cost `f_F` of one accept bit. -/
def Figures.bit : ℝ := fF α (1 / r.p) (D0 r.B F.ψ F.E) εs
end AllLive
