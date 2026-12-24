import LowerBounds.Joint.Statement.Transfer

/-!
# Two sides that share a short nonce: helpers, and accepted responses

Statements only; `LowerBounds.Joint.Main` proves each claim.

* `ClaimHelpers`, `ClaimHelpersVar`: if two coalitions that may each be corrupt hold the nonce between them as a sum, no
  oblivious transfer is needed, but the same number of bits must pass through the parties that neither holds.
* `ClaimAcceptedCalls`, `ClaimAcceptedHelpers`: the same two bounds from a statistical premise on accepted
  responses. Whether a reduction to the stock signer gives it is a separate question.
* `ClaimCallsClipped`: the bound on calls for a nonce with tails.
* `ClaimCaught`: the bound on calls from a premise on boxes alone, with a width for each coordinate. It speaks of views
  after the commitment opens, when the low part of `A y` is a second short block. Its premises on lattice points are
  heuristic there.

As in `Statement/Nonce.lean`, coalitions are unbounded and hold all keys and the hash, so only fresh coins hide. Except in
`ClaimCaught`, views end before the commitment opens.
-/

noncomputable section
open Finset

namespace LowerBounds.Joint

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K]
  {M A B : Type}

/-- What the parties of `S` see, with the whole key. -/
def Protocol.view (π : Protocol ι X K M A B) (S : Finset ι) (z : K × ∀ i, X i) : K × ∀ i : S, K × X i × List M :=
  (z.1, fun i => π.see z i)

/-- The number of messages between `S` and `S'`, both ways. -/
def sendsBetween (S S' : Finset ι) : List (Step ι X M A B) → ℕ
  | [] => 0
  | .send i j _ :: P => (if i ∈ S ∧ j ∈ S' ∨ i ∈ S' ∧ j ∈ S then 1 else 0) + sendsBetween S S' P
  | .call .. :: P => sendsBetween S S' P

/-- Two coalitions `S₁` and `S₂` hold shares modulo `q` of a nonce of `n` coordinates, each of width `W`. They may overlap,
as they do in a corrupt coordinator. -/
def Protocol.SharedBy (π : Protocol ι X K M A B) (S₁ S₂ : Finset ι) {n : ℕ} (q W : ℤ)
    (Y : (K × ∀ i, X i) → Fin n → ℤ) : Prop :=
  (∃ (y₁ : _ → Fin n → ℤ) (y₂ : _ → Fin n → ℤ), ∀ z k, Y z k ≡ y₁ (π.view S₁ z) k + y₂ (π.view S₂ z) k [ZMOD q]) ∧
    ∀ k, Width W fun z => (Y z k : ℝ)
end

/-- **Helpers carry the bits.** In a protocol of messages alone, over an alphabet `M`, let two coalitions share a short
nonce, `2 W < q`, and call the other parties helpers. Let `u` be the expected number of messages between the helpers and
the parties that only `S₂` holds. Then `2^(H₂/n) + 2^((H₁ - u log₂|M|)/n) ≤ W + 2`, where `H₁`, `H₂` are the entropies of
the nonce in the eyes of the two coalitions. So `u log₂|M|` meets the bound on calls between a pair of signers. -/
def ClaimHelpers : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K] {M A B : Type}
    [Fintype M] [Nonempty M] (π : Protocol ι X K M A B) (S₁ S₂ : Finset ι) (n : ℕ) (q W : ℤ)
    (Y : (K × ∀ i, X i) → Fin n → ℤ), 0 < n → π.Plain → π.SharedBy S₁ S₂ q W Y → 2 * W < q →
    (2 : ℝ) ^ (condEnt π.wt (π.view S₂) Y / n) + 2 ^ ((condEnt π.wt (π.view S₁) Y -
      (∑ κ, π.key κ * sendsBetween (S₂ \ S₁) (S₁ ∪ S₂)ᶜ (π.steps κ)) * Real.logb 2 (Fintype.card M)) / n) ≤ W + 2

/-- **The same for variances**, as a Gaussian nonce needs: the two entropy powers sum to at most `σ² + 1/6`. -/
def ClaimHelpersVar : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K] {M A B : Type}
    [Fintype M] [Nonempty M] (π : Protocol ι X K M A B) (S₁ S₂ : Finset ι) (n : ℕ) (q W : ℤ)
    (Y : (K × ∀ i, X i) → Fin n → ℤ), 0 < n → π.Plain → π.SharedBy S₁ S₂ q W Y → 2 * W < q →
    ((2 : ℝ) ^ (2 * condEnt π.wt (π.view S₂) Y / n) + 2 ^ (2 * (condEnt π.wt (π.view S₁) Y -
      (∑ κ, π.key κ * sendsBetween (S₂ \ S₁) (S₁ ∪ S₂)ᶜ (π.steps κ)) * Real.logb 2 (Fintype.card M)) / n)) /
        (2 * Real.pi * Real.exp 1) ≤ (∑ k, π.var fun z => Y z k) / n + 1 / 6

/-- The accepted response `z` is spread out in the eyes of the view `g`: for every set `E` chosen from the view, the chance
that the attempt passes with `z` in `E` is at most `D` times the mean share of `E` in a box of `V` points. A view that fixes `z` forces `D ≥ p V`, and a view
with `w₁` forces `D` near `2^6144`; the bounds below are empty from about `D = 2^1270` on at the sizes of ML-DSA-65. -/
def Dominated {Ω T : Type*} [Fintype Ω] {n : ℕ} (w : Ω → ℝ) (g : Ω → T) (pass : Ω → Prop) (z : Ω → Fin n → ℤ)
    (D V : ℝ) : Prop :=
  ∀ E : T → Finset (Fin n → ℤ), pr w (fun ω => pass ω ∧ z ω ∈ E (g ω)) ≤ D * (∑ ω, w ω * (E (g ω)).card) / V

/-- **Calls, from accepted responses.** Let a pass show `z` within `β` of the nonce in each coordinate, dominated in the
eyes of all but `i` and of all but `j`. Charge every call between `i` and `j` to `j`, and let these calls hide at most `N`
values in all. Put `s = W + 2 + 4 β`. Then for each `a` in `[0, s]` the chance of a pass is at most
`D (aⁿ + N (s - a)ⁿ) / V`. With `aⁿ = p V / 2D` for the pass chance `p`, this gives `N ≥ p V / (2 D (s - a)ⁿ)`. -/
def ClaimAcceptedCalls : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K] {M A B : Type}
    [Fintype A] [Fintype B] [DecidableEq M] (π : Protocol ι X K M A B) (LA LB n N : ℕ) (q W β : ℤ)
    (Y z : (K × ∀ i, X i) → Fin n → ℤ) (pass : (K × ∀ i, X i) → Prop) (i j : ι) (χ : K → ℕ → ι → ι → Bool)
    (D V a : ℝ), i ≠ j → Hides π.f LA LB → π.ShortSum q W Y → 2 * W < q → 0 ≤ β →
    (∀ ω k, pass ω → |z ω k - Y ω k| ≤ β) → (∀ κ, charged {i, j} (χ κ) i (π.steps κ) = 0) →
    (∀ κ, LA ^ (charged {i, j} (χ κ) j (π.steps κ)).1 * LB ^ (charged {i, j} (χ κ) j (π.steps κ)).2 ≤ N) →
    0 ≤ D → 0 < V → Dominated π.wt (π.others i) pass z D V → Dominated π.wt (π.others j) pass z D V →
    0 ≤ a → a ≤ W + 2 + 4 * β → pr π.wt pass ≤ D * (a ^ n + N * (W + 2 + 4 * β - a) ^ n) / V

/-- **Helpers, from accepted responses.** The same, with `N` the number of values of the messages between the helpers and
the parties that only `S₂` holds. -/
def ClaimAcceptedHelpers : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K] {M A B : Type}
    [Fintype M] (π : Protocol ι X K M A B) (S₁ S₂ : Finset ι) (n N : ℕ) (q W β : ℤ)
    (Y z : (K × ∀ i, X i) → Fin n → ℤ) (pass : (K × ∀ i, X i) → Prop) (D V a : ℝ),
    π.Plain → π.SharedBy S₁ S₂ q W Y → 2 * W < q → 0 ≤ β → (∀ ω k, pass ω → |z ω k - Y ω k| ≤ β) →
    (∀ κ, Fintype.card M ^ sendsBetween (S₂ \ S₁) (S₁ ∪ S₂)ᶜ (π.steps κ) ≤ N) →
    0 ≤ D → 0 < V → Dominated π.wt (π.view S₁) pass z D V → Dominated π.wt (π.view S₂) pass z D V →
    0 ≤ a → a ≤ W + 2 + 4 * β → pr π.wt pass ≤ D * (a ^ n + N * (W + 2 + 4 * β - a) ^ n) / V

/-- No `N` boxes of at most `v` points each, chosen from the view `g`, catch a pass with chance above `c`. A box is given by
its least and largest corners. -/
def Uncaught {Ω T : Type*} [Fintype Ω] {n : ℕ} (w : Ω → ℝ) (g : Ω → T) (pass : Ω → Prop) (z : Ω → Fin n → ℤ) (N : ℕ)
    (v c : ℝ) : Prop :=
  ∀ E : T → Finset ((Fin n → ℤ) × (Fin n → ℤ)),
    (∀ t, (E t).card ≤ N ∧ ∀ b ∈ E t, ((Fintype.piFinset fun k => Icc (b.1 k) (b.2 k)).card : ℝ) ≤ v) →
    pr w (fun ω => pass ω ∧ ∃ b ∈ E (g ω), ∀ k, b.1 k ≤ z ω k ∧ z ω k ≤ b.2 k) ≤ c

/-- **Calls, from boxes.** Let coordinate `k` of `Y` be congruent to a sum of pieces and have width `W k`, let a pass show `z`
within `β k` of it, and put `s k = W k + 2 + 4 β k`. Charge every call between `i` and `j` to `j`, hiding at most `N` values. For
each `θ` in `[0, 1]`, the pass chance is at most the best catch by one box of `θⁿ ∏ s` points that all but `i` name, plus that by `N` boxes of
`(1 - θ)ⁿ ∏ s` points that all but `j` name. Once `w₁` is open, take for `Y` the nonce with the low part of `A y`: it lies on a
lattice, and the premises count lattice points in boxes. -/
def ClaimCaught : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K] {M A B : Type}
    [Fintype A] [Fintype B] [DecidableEq M] (π : Protocol ι X K M A B) (LA LB n N : ℕ) (q : ℤ) (W β : Fin n → ℤ)
    (Y z : (K × ∀ i, X i) → Fin n → ℤ) (y : ∀ i, K × X i × List M → Fin n → ℤ) (pass : (K × ∀ i, X i) → Prop) (i j : ι)
    (χ : K → ℕ → ι → ι → Bool) (θ c₁ c₂ : ℝ), i ≠ j → Hides π.f LA LB →
    (∀ ω k, Y ω k ≡ ∑ l, y l (π.see ω l) k [ZMOD q]) → (∀ k, Width (W k) fun ω => (Y ω k : ℝ)) → (∀ k, 2 * W k < q) →
    (∀ k, 0 ≤ β k) → (∀ ω k, pass ω → |z ω k - Y ω k| ≤ β k) → (∀ κ, charged {i, j} (χ κ) i (π.steps κ) = 0) →
    (∀ κ, LA ^ (charged {i, j} (χ κ) j (π.steps κ)).1 * LB ^ (charged {i, j} (χ κ) j (π.steps κ)).2 ≤ N) →
    0 ≤ θ → θ ≤ 1 → Uncaught π.wt (π.others i) pass z 1 (θ ^ n * ∏ k, ((W k : ℝ) + 2 + 4 * β k)) c₁ →
    Uncaught π.wt (π.others j) pass z N ((1 - θ) ^ n * ∏ k, ((W k : ℝ) + 2 + 4 * β k)) c₂ → pr π.wt pass ≤ c₁ + c₂

open Classical in
/-- **Calls, for a nonce with tails.** Let each coordinate be congruent to a sum of pieces, with no bound on its range, and
clip it to `[a k, a k + W]` with `2 W < q`. The bound of `ClaimCalls` holds for the clipped nonce, with `4 T ε W²` added to the
variance of a coordinate that leaves its interval with chance `ε`. -/
def ClaimCallsClipped : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K] {M A B : Type}
    [Fintype A] [Fintype B] [DecidableEq M] (π : Protocol ι X K M A B) (LA LB n : ℕ) (q W : ℤ) (a : Fin n → ℤ)
    (Y : (K × ∀ i, X i) → Fin n → ℤ) (y : ∀ i, K × X i × List M → Fin n → ℤ) (U : Finset ι)
    (χ : K → ℕ → ι → ι → Bool), 0 < n → Hides π.f LA LB → (∀ z k, Y z k ≡ ∑ i, y i (π.see z i) k [ZMOD q]) →
    0 ≤ W → 2 * W < q →
    let Yc (z : K × ∀ i, X i) (k : Fin n) : ℤ := max (a k) (min (Y z k) (a k + W))
    ∑ h ∈ U, (2 : ℝ) ^ (2 * π.net LA LB U χ Yc h / n) / (2 * Real.pi * Real.exp 1) ≤
      (∑ k, (π.var (fun z => Yc z k) + 4 * Fintype.card ι * π.mean (fun z => if Yc z k = Y z k then 0 else 1) * W ^ 2)) / n +
        U.card / 12

end LowerBounds.Joint
