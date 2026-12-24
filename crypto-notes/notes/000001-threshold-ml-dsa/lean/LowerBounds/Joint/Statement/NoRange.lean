import LowerBounds.Joint.Statement.Sides

/-!
# Calls and helpers with no condition on the range of the nonce

Statements only; `LowerBounds.Joint.Main` proves each claim.

The bounds from accepted responses ask that the nonce stays in a box. Here only a pass does. Two sides hold shares in
`ℤ_q^n`, the key shifts their sum (it holds the challenge too, independent of the coins, as in a proof that fixes the
challenge first and programs the hash), and a pass
shows the result in the verifier's box. If the second share is spread out, the first must miss the box often or be more
likely than domination allows; if it sits in a few small balls, the side that does not know it names these balls.
-/

noncomputable section
open Finset

namespace LowerBounds.Joint

/-- `Dominated` for a response in any type: a pass with `z` in a set chosen from the view has chance at most `C` times the mean
share of the set in `V` points. -/
def DominatedIn {Ω T G : Type*} [Fintype Ω] (w : Ω → ℝ) (g : Ω → T) (pass : Ω → Prop) (z : Ω → G) (C V : ℝ) : Prop :=
  ∀ E : T → Finset G, pr w (fun ω => pass ω ∧ z ω ∈ E (g ω)) ≤ C * (∑ ω, w ω * (E (g ω)).card) / V

/-- `z` lies in the box of `s` residues per coordinate that starts at `lo`. -/
def InBox {q n : ℕ} (lo : Fin n → ZMod q) (s : ℕ) (z : Fin n → ZMod q) : Prop := ∀ k, (z k - lo k).val < s

/-- The bound on the pass chance `P`, when one side is left with `N` cases. For all `ε, R > 0` it is at most
`C N (2 e (R + n) / (n s))ⁿ / ε + √(C (ε + e^(-R/s)))`. With `ε = p² / 8C` and `R = ξ s`, `ξ = ln (8C / p²)`, a pass chance of at least
`p` needs `N ≥ (p³ / 16 C²) (n / (2 e (ξ + n/s)))ⁿ`. -/
def NoRangeBound (P C : ℝ) (N n s : ℕ) : Prop :=
  (∀ ε R : ℝ, 0 < ε → 0 < R →
    P ≤ C * N * (2 * Real.exp 1 * (R + n) / (n * s)) ^ n / ε + √(C * (ε + Real.exp (-R / s)))) ∧
  ∀ p : ℝ, 0 < p → p ≤ P → p ^ 2 < 8 * C →
    p ^ 3 / (16 * C ^ 2) ≤ N * (2 * Real.exp 1 * (Real.log (8 * C / p ^ 2) + n / s) / n) ^ n

/-- **Calls, with no range.** The parties hold pieces in `ℤ_q^n`, and a pass shows their sum plus a shift in a box of side `s`,
`2 s ≤ q`, dominated in the eyes of all but `i` and of all but `j`. Every call between `i` and `j` is charged to `j`, and these calls
hide at most `N` values in all. -/
def ClaimNoRangeCalls : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K] {M A B : Type}
    [Fintype A] [Fintype B] [DecidableEq M] (π : Protocol ι X K M A B) (LA LB n N q s : ℕ) [NeZero q]
    (y : ∀ i, K × X i × List M → Fin n → ZMod q) (shift : K → Fin n → ZMod q) (lo : Fin n → ZMod q)
    (pass : (K × ∀ i, X i) → Prop) (i j : ι) (χ : K → ℕ → ι → ι → Bool) (C : ℝ),
    0 < n → 0 < s → 2 * s ≤ q → i ≠ j → Hides π.f LA LB → (∀ κ, charged {i, j} (χ κ) i (π.steps κ) = 0) →
    (∀ κ, LA ^ (charged {i, j} (χ κ) j (π.steps κ)).1 * LB ^ (charged {i, j} (χ κ) j (π.steps κ)).2 ≤ N) → 0 ≤ C →
    let z (ω : K × ∀ i, X i) := ∑ l, y l (π.see ω l) + shift ω.1
    (∀ ω, pass ω → InBox lo s (z ω)) → DominatedIn π.wt (π.others i) pass z C (s ^ n) →
    DominatedIn π.wt (π.others j) pass z C (s ^ n) → NoRangeBound (pr π.wt pass) C N n s

/-- **Helpers, with no range.** The same for two coalitions in a protocol of messages alone, with `N` the number of values
of the messages between the helpers and the parties that only `S₂` holds. -/
def ClaimNoRangeHelpers : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K] {M A B : Type}
    [Fintype M] (π : Protocol ι X K M A B) (S₁ S₂ : Finset ι) (n N q s : ℕ) [NeZero q]
    (y₁ : (K × ∀ i : S₁, K × X i × List M) → Fin n → ZMod q) (y₂ : (K × ∀ i : S₂, K × X i × List M) → Fin n → ZMod q)
    (shift : K → Fin n → ZMod q) (lo : Fin n → ZMod q) (pass : (K × ∀ i, X i) → Prop) (C : ℝ),
    0 < n → 0 < s → 2 * s ≤ q → π.Plain →
    (∀ κ, Fintype.card M ^ sendsBetween (S₂ \ S₁) (S₁ ∪ S₂)ᶜ (π.steps κ) ≤ N) → 0 ≤ C →
    let z (ω : K × ∀ i, X i) := y₁ (π.view S₁ ω) + y₂ (π.view S₂ ω) + shift ω.1
    (∀ ω, pass ω → InBox lo s (z ω)) → DominatedIn π.wt (π.view S₁) pass z C (s ^ n) →
    DominatedIn π.wt (π.view S₂) pass z C (s ^ n) → NoRangeBound (pr π.wt pass) C N n s

end LowerBounds.Joint
