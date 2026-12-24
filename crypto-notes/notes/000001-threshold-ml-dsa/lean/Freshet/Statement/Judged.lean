import Mathlib
/-! # A receiver that judges each vote alone

Our fifth lower bound asks what it costs to check each vote of a quorum on arrival, before the quorum is in. Let
receiver `r` judge the vote of party `i` alone, from public data and its own state. True votes pass, and a cheater that
knows the public data, the states of up to `f - 1` other parties and up to `2f` votes passes a false vote with chance at
most `ε`, against any strategy. Let the true vote keep `h` bits of min-entropy given up to `f` states and `2f` votes,
and put `ε' = ε + 2^(-h)`. Then the receiver's state holds at least `2f log(1/ε')` of entropy for the view, and a vote
at least `h log 2 + f log(1/ε')` beside the public data and `2f` other votes.

The proof is Simmons's bound: a cheater that draws its vote from the vote's law given what it knows, apart from the
receiver's state, passes with chance at least `exp(-I)`, where `I` is the information between the vote and that state
given what the cheater knows. Its vote is true with chance at most `2^(-h)`. So `I ≥ log(1/ε')`. The chain rule over
`2f` voters gives the state, and over `f` receivers, each state joining those the cheater knows in turn, the vote.

**The model.** A finite probability space carries all values: public data, votes and states. Entropy is Shannon's, in
nats, of the laws of these values; `2^(-h)` is a chance, so `h` is in bits. Cheaters are any laws on votes given what
they know, so unbounded. A receiver's judgement is any test of public data, its state and a vote. -/
open Finset
open scoped BigOperators
set_option synthInstance.maxSize 512
namespace Freshet.Judged

/-- A finite probability space: weights that add up to one. -/
structure Space (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ w ω
  one : ∑ ω, w ω = 1

namespace Space
variable {Ω : Type} [Fintype Ω] (S : Space Ω)
/-- The chance that `X` takes the value `a`. -/
def law {α : Type} [DecidableEq α] (X : Ω → α) (a : α) : ℝ := ∑ ω, if X ω = a then S.w ω else 0
/-- Shannon's entropy of `X`, in nats. -/
noncomputable def H {α : Type} [Fintype α] [DecidableEq α] (X : Ω → α) : ℝ := ∑ a, Real.negMulLog (S.law X a)
/-- The entropy of `X` given `Y`. -/
noncomputable def condH {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (X : Ω → α) (Y : Ω → β) :
    ℝ := S.H (fun ω => (X ω, Y ω)) - S.H Y
/-- The information between `X` and `Y` given `Z`. -/
noncomputable def info {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
    [DecidableEq γ] (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  S.H (fun ω => (X ω, Z ω)) + S.H (fun ω => (Y ω, Z ω)) - S.H (fun ω => (X ω, Y ω, Z ω)) - S.H Z
end Space

/-- The parties, their votes and states, and the public data of one view, with each receiver's judgement. -/
structure Votes (Ω : Type) [Fintype Ω] (N : ℕ) where
  (Pub Vt Ks : Type) [fP : Fintype Pub] [dP : DecidableEq Pub] [fV : Fintype Vt] [dV : DecidableEq Vt]
  [fK : Fintype Ks] [dK : DecidableEq Ks]
  pub : Ω → Pub
  vote : Fin N → Ω → Vt
  state : Fin N → Ω → Ks
  /-- `judge r i d k v`: receiver `r`, with public data `d` and state `k`, takes `v` as the vote of party `i`. -/
  judge : Fin N → Fin N → Pub → Ks → Vt → Bool
attribute [instance] Votes.fP Votes.dP Votes.fV Votes.dV Votes.fK Votes.dK

namespace Votes
variable {Ω : Type} [Fintype Ω] {N : ℕ} (X : Votes Ω N)
/-- What a cheater knows: the public data, the states of the parties in `D` and the votes of those in `Sv`. -/
def knows (D Sv : Finset (Fin N)) (ω : Ω) : X.Pub × (Fin N → Option X.Ks) × (Fin N → Option X.Vt) :=
  (X.pub ω, fun j => if j ∈ D then some (X.state j ω) else none, fun j => if j ∈ Sv then some (X.vote j ω) else none)
/-- The cases of the claim: party `i` cheats against receiver `r ≠ i` and knows the states of `D`, at most `f - 1`
parties other than `r`, and the votes of `Sv ⊇ D`, at most `2f` parties other than `i`. -/
def Case {N : ℕ} (f : ℕ) (r i : Fin N) (D Sv : Finset (Fin N)) : Prop :=
  i ≠ r ∧ r ∉ D ∧ i ∉ Sv ∧ D ⊆ Sv ∧ D.card + 1 ≤ f ∧ Sv.card ≤ 2 * f
end Votes

open Votes in
/-- **Judged alone.** Let true votes pass. Let every cheater of the form above, drawing its vote by any law `σ` given
what it knows, pass a false vote with chance at most `ε`. Let a true vote, given the public data, the states of at most
`f` parties and the votes of at most `2f` others, take no value with chance above `2^(-h)`. Then for `ε' = ε + 2^(-h)`:
the state of any receiver keeps at least `2f log(1/ε')` beside the public data, if `N ≥ 2f + 1`; and the vote of any
party keeps at least `h log 2 + f log(1/ε')` beside the public data and the votes of any `2f` others that include `f`
receivers. With no state the first bound forces `ε ≥ 1 - 2^(-h)` when `f ≥ 1`, since a constant state has entropy 0. The
premise on `h` follows from the one of the lower bound, where `h` is the min-entropy of what a quorum opens given `f`
states and `f` votes, since `2f` votes and one more open that value. -/
def Claim : Prop := ∀ (Ω : Type) [Fintype Ω] (S : Space Ω) (N f : ℕ) (X : Votes Ω N) (ε h : ℝ),
  (∀ r i ω, X.judge r i (X.pub ω) (X.state r ω) (X.vote i ω) = true) →
  (∀ r i D Sv, Votes.Case f r i D Sv →
    ∀ σ : X.Pub × (Fin N → Option X.Ks) × (Fin N → Option X.Vt) → X.Vt → ℝ, (∀ z v, 0 ≤ σ z v) → (∀ z, ∑ v, σ z v = 1) →
    ∑ ω, S.w ω * ∑ v, σ (X.knows D Sv ω) v *
      (if X.judge r i (X.pub ω) (X.state r ω) v = true ∧ v ≠ X.vote i ω then 1 else 0) ≤ ε) →
  (∀ i (D Sv : Finset (Fin N)), i ∉ Sv → D ⊆ Sv → D.card ≤ f → Sv.card ≤ 2 * f →
    ∀ z v, S.law (fun ω => (X.knows D Sv ω, X.vote i ω)) (z, v) ≤ (2 : ℝ)⁻¹ ^ h * S.law (X.knows D Sv) z) →
  (∀ r, 2 * f + 1 ≤ N → 2 * f * Real.log (1 / (ε + (2 : ℝ)⁻¹ ^ h)) ≤ S.condH (X.state r) X.pub) ∧
  (∀ i (Sv R : Finset (Fin N)), i ∉ Sv → R ⊆ Sv → R.card = f → Sv.card ≤ 2 * f →
    h * Real.log 2 + f * Real.log (1 / (ε + (2 : ℝ)⁻¹ ^ h)) ≤ S.condH (X.vote i) (X.knows ∅ Sv))

end Freshet.Judged
