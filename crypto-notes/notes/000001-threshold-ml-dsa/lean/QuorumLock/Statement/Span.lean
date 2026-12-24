import Mathlib
import Common.Basic
/-! # The quorum lock: rows for different messages do not add up

A quorum lock hides a payload inside each vote until a quorum has voted for one message. The `N` parties hold rows and
columns of `K + 1` random polynomials `Φ₀, …, Φ_K` in two variables, of degree `N - f - 1` in the first and `f` in the second.
A hash of the message gives multipliers `α₁, …, α_K`, and `Φ = Φ₀ + ∑ αₖ Φₖ`. Party `i` shows the row `Φ(xᵢ, ·)` and
encrypts its payload under the key `Φ(0, xᵢ)`.

This file states the algebra. Once the rows and columns of the `g ≤ f` corrupt parties are taken out, each polynomial
keeps `D = N - f - g` free coefficients in the first variable. An honest vote at the point `x` for a message with
multipliers `α` shows the linear functional `(1, α) ⊗ (1, x, …, x^(D-1))` of these coefficients, and the keys of the message
are read by `(1, α) ⊗ (1, 0, …, 0)`. So `D` honest votes for one message give its keys. The claims bound the chance, over
uniform multipliers, that votes for several messages give the keys of a message with fewer than `D` votes.

The model fixes the messages before the multipliers are drawn, and lets the votes depend on the multipliers. Messages
that an adversary picks after seeing earlier multipliers are covered by the hiding game (`Statement.Hiding`). -/
open Finset
open scoped BigOperators
namespace QuorumLock

section Functionals
variable {F : Type} [Field F]
/-- The functional `a ⊗ (1, x, …, x^(D-1))`, as an array indexed by the polynomial `k` and the power `i`. -/
def tensor {K D : ℕ} (a : Fin (K + 1) → F) (x : F) : Fin (K + 1) → Fin D → F := fun k i => a k * x ^ (i : ℕ)
/-- The multipliers `(1, α₁, …, α_K)` of a message whose hash is `(α₁, …, α_K)`. -/
def mult {K : ℕ} (h : Fin K → F) : Fin (K + 1) → F := Fin.cons 1 h
/-- The point of an honest voter (`some i`), or the point 0 that reads the keys (`none`). -/
def point {ι : Type} (x : ι → F) : Option ι → F
  | none => 0
  | some i => x i
end Functionals

/-- The honest voters `ι` vote for messages (`vote i = some g`) or abstain. The event: some message `t` has fewer than `D`
voters, and yet the functional of its keys lies in the span of the functionals that the votes show. -/
def KeyInSpan {F : Type} [Field F] {ι G : Type} [Fintype ι] [DecidableEq G] (K D : ℕ) (x : ι → F)
    (H : G → Fin K → F) (vote : ι → Option G) : Prop :=
  ∃ t : G, (univ.filter (fun i => vote i = some t)).card < D ∧
    tensor (D := D) (mult (H t)) 0 ∈
      Submodule.span F {v | ∃ i g, vote i = some g ∧ v = tensor (D := D) (mult (H g)) (x i)}

/-- A linear relation that puts a key in the span and uses every message of `G`. The set `S` holds the point 0 and points
of voters, `grp` gives each point its message, and every coefficient `lam a` is nonzero. The message of the point 0 has at
most `D` points, the point 0 among them, so it has fewer than `D` voters. -/
def Relation {F : Type} [Field F] {ι G : Type} [DecidableEq G] (K D : ℕ) (x : ι → F) (H : G → Fin K → F) : Prop :=
  ∃ (S : Finset (Option ι)) (grp : Option ι → G) (lam : Option ι → F),
    none ∈ S ∧ (∀ a ∈ S, lam a ≠ 0) ∧ (∀ g, ∃ a ∈ S, grp a = g) ∧
    (S.filter (fun a => grp a = grp none)).card ≤ D ∧
    ∑ a ∈ S, lam a • tensor (D := D) (mult (H (grp a))) (point x a) = 0

/-- The probability of a property of the multipliers `H : G → F^K` of all messages, for a uniform `H`. -/
noncomputable def tableProb {F G : Type} [Fintype F] [Fintype G] (K : ℕ) (E : (G → Fin K → F) → Prop) : ℝ := by
  classical exact ((univ.filter E).card : ℝ) / (Fintype.card (G → Fin K → F) : ℝ)

/-! ## The bound for a relation among `r` messages

The first bound reads a relation on `m` points as `K` rational functions whose common denominators grow by the degrees
`e₁, …, e_K`. The `j`-th multipliers of `needed j` messages then fix the `j`-th multipliers of all `r` messages, and each
multiplier that is so fixed costs a factor `1/|F|`. The second bound counts matrices of multipliers of low rank. -/

/-- `dⱼ = e₁ + ⋯ + eⱼ`. -/
def partialSum {K : ℕ} (e : Fin K → ℕ) (j : Fin K) : ℕ := ∑ i : Fin K, if i ≤ j then e i else 0
/-- `d_K = e₁ + ⋯ + e_K`. -/
def totalSum {K : ℕ} (e : Fin K → ℕ) : ℕ := ∑ i, e i
/-- `min(r, ⌈r (dⱼ + eⱼ + 1) / m⌉)`, the number of messages whose `j`-th multipliers fix the others. -/
def needed (r m : ℕ) {K : ℕ} (e : Fin K → ℕ) (j : Fin K) : ℕ := min r ((r * (partialSum e j + e j + 1) + m - 1) / m)
/-- The number of multipliers that are fixed by the others. -/
def fixedCount (r m : ℕ) {K : ℕ} (e : Fin K → ℕ) : ℕ := ∑ j, (r - needed r m e j)
/-- The shapes that a relation can have: `r ≤ m ≤ N - g + 1` points, and `d_K ≤ m - D - 1`. -/
def Admissible (r N g D m : ℕ) {K : ℕ} (e : Fin K → ℕ) : Prop :=
  r ≤ m ∧ m ≤ N - g + 1 ∧ D + 1 ≤ m ∧ totalSum e + D + 1 ≤ m
/-- The least number of fixed multipliers over all shapes, or 0 if there is no shape. -/
noncomputable def codim (K r N g D : ℕ) : ℕ :=
  sInf {c | ∃ (m : ℕ) (e : Fin K → ℕ), Admissible r N g D m e ∧ c = fixedCount r m e}
/-- `ϱ = max(1, ⌊r/2⌋)`. -/
def halfRank (r : ℕ) : ℕ := max 1 (r / 2)
/-- The first bound, `r (r + 2)^N (f + 1)^(K + 1) |F|^(-codim)`, for a field of `Fc` elements. -/
noncomputable def boundOne (Fc : ℕ) (K r N f g D : ℕ) : ℝ :=
  r * ((r : ℝ) + 2) ^ N * ((f : ℝ) + 1) ^ (K + 1) * (Fc : ℝ) ^ (-(codim K r N g D : ℤ))
/-- The second bound, `2 |F|^(-ϱ (K + 1 + ϱ - r))`. -/
noncomputable def boundTwo (Fc : ℕ) (K r : ℕ) : ℝ :=
  2 * (Fc : ℝ) ^ (-((halfRank r : ℤ) * ((K : ℤ) + 1 + halfRank r - r)))
/-- The smaller of the two bounds. It is 0 for `r > N - g + 1`, since a relation has at most `N - g + 1` points. -/
noncomputable def spanBound (Fc K r N f g D : ℕ) : ℝ :=
  if N - g + 1 < r then 0 else min (boundOne Fc K r N f g D) (boundTwo Fc K r)
/-- The union bound over all sets of at least two among `Q` messages. -/
noncomputable def spanSum (Fc K N f g Q : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 2 Q, (Q.choose r : ℝ) * spanBound Fc K r N f g (N - f - g)

/-! ## Claims -/

/-- **A relation among given messages is unlikely.** Take `N ≥ 3f + 1` parties with `g ≤ f` corrupt, at most `N - g` honest
voters at distinct nonzero points, and `r ≥ 2` messages with uniform multipliers. A relation that uses all `r` messages
exists with probability at most `spanBound`. -/
def RelationBound : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (ι G : Type) [Fintype ι] [DecidableEq ι] [Fintype G]
    [DecidableEq G] (x : ι → F) (N f g K : ℕ),
    Function.Injective x → (∀ i, x i ≠ 0) → 3 ≤ Fintype.card F → 3 * f + 1 ≤ N → g ≤ f →
    Fintype.card ι ≤ N - g → 2 ≤ Fintype.card G →
    tableProb K (Relation (G := G) K (N - f - g) x) ≤ spanBound (Fintype.card F) K (Fintype.card G) N f g (N - f - g)

/-- **Rows for different messages do not add up.** For a set `G` of messages with uniform multipliers, the probability
that some choice of votes, made after the multipliers are known, gives the keys of a message with fewer than
`N - f - g` honest voters is at most `spanSum`. -/
def SlotBound : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (ι G : Type) [Fintype ι] [DecidableEq ι] [Fintype G]
    [DecidableEq G] (x : ι → F) (N f g K : ℕ),
    Function.Injective x → (∀ i, x i ≠ 0) → 3 ≤ Fintype.card F → 3 * f + 1 ≤ N → g ≤ f → Fintype.card ι ≤ N - g →
    tableProb K (fun H : G → Fin K → F => ∃ vote : ι → Option G, KeyInSpan K (N - f - g) x H vote) ≤
      spanSum (Fintype.card F) K N f g (Fintype.card G)

/-- **The sum at the design's sizes.** With five multipliers, a field of `q^9` elements for the modulus `q` of ML-DSA, at
most 200 parties and `Q ≤ 2^192` messages, the sum is at most `2^(-112) (Q / 2^192)^2`. -/
def SumBound : Prop :=
  ∀ Q N f g : ℕ, Q ≤ 2 ^ 192 → 3 * f + 1 ≤ N → g ≤ f → N ≤ 200 →
    spanSum (Common.q ^ 9) 5 N f g Q ≤ (2 : ℝ)⁻¹ ^ 112 * ((Q : ℝ) / 2 ^ 192) ^ 2

end QuorumLock
