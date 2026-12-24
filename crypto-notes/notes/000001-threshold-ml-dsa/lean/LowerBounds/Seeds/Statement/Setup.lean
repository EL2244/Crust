import LowerBounds.Common.Entropy
/-!
# The set-up pays for each round

Each party draws its own randomness, independently of the others, so no two parties share a key. A set-up publishes
data and delivers data to each party. In each round each party has a share, any `q` shares open the round's seed, and
any `q - 1` leave it hidden. Then the `N` shares of a round are correlated, since each share beyond a quorum must
agree with the seed. Only the set-up's data can create this correlation.

Hiding is against an unbounded observer of all public data. So pins must be struck from the public data or hide in
Shannon's sense, and BLS lies outside, since its public keys fix every seed. A party's own randomness may be read as
the answers of a random oracle under a key that only this party uses.
-/
noncomputable section
namespace LowerBounds.Seeds
open Finset LowerBounds.Entropy
open scoped Classical

/-- The shares of the parties in `S`. -/
def only {Ω X : Type} {N : ℕ} (S : Finset (Fin N)) (x : Fin N → Ω → X) (ω : Ω) : Fin N → Option X :=
  fun i => if i ∈ S then some (x i ω) else none

/-- A dealt seed on a finite probability space: each party's own randomness `own`, the public data `pub`, the data
`sent` to each party, and for each round the parties' shares and the seed. -/
structure Dealt (Ω : Type) [Fintype Ω] (N : ℕ) (Own Pub Sent Share Val : Type) where
  w : Ω → ℝ
  hw : IsProb w
  own : Fin N → Ω → Own
  pub : Ω → Pub
  sent : Fin N → Ω → Sent
  share : ℕ → Fin N → Ω → Share
  seed : ℕ → Ω → Val

namespace Dealt
variable {Ω : Type} [Fintype Ω] {N : ℕ} {Own Pub Sent Share Val : Type} (X : Dealt Ω N Own Pub Sent Share Val)
/-- What is public when round `v` begins: the set-up's public data and all shares of earlier rounds. -/
def before (v : ℕ) (ω : Ω) : Pub × (Fin v → Fin N → Share) := (X.pub ω, fun u i => X.share u i ω)
/-- A party computes its share from its own randomness, the data sent to it and what is public. -/
def Local (m : ℕ) : Prop :=
  ∀ v < m, ∀ i, Det (X.share v i) fun ω => ((X.own i ω, X.sent i ω), X.before v ω)
/-- Any `q` shares of a round open its seed. -/
def Opens (m q : ℕ) : Prop :=
  ∀ v < m, ∀ S : Finset (Fin N), S.card = q → Det (X.seed v) fun ω => (X.before v ω, only S (X.share v) ω)
/-- Any `q - 1` shares of a round leave its seed `lam` bits of entropy. -/
def Hides (m q : ℕ) (lam : ℝ) : Prop :=
  ∀ v < m, ∀ S : Finset (Fin N), S.card = q - 1 →
    lam ≤ Hc X.w (X.seed v) (fun ω => (X.before v ω, only S (X.share v) ω)) / Real.log 2
/-- The entropy, in bits, of what the set-up publishes and delivers. -/
def cost : ℝ := (H X.w X.pub + ∑ i, H X.w (X.sent i)) / Real.log 2
end Dealt

/-- **The price of the set-up.** For `m` rounds it publishes or delivers at least `m (N - q) lam` bits. With
`q = N - f` these are `f` values a round. -/
def ClaimSetup : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (N : ℕ) (Own Pub Sent Share Val : Type) (X : Dealt Ω N Own Pub Sent Share Val) (m q : ℕ)
    (lam : ℝ), 1 ≤ q → q ≤ N → Independent X.w X.own → X.Local m → X.Opens m q → X.Hides m q lam →
    m * ((N - q : ℕ) * lam) ≤ X.cost

end LowerBounds.Seeds
