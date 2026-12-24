import LowerBounds.Common.Entropy
/-!
# Seeds that outlast the loss of dealt data, when nodes send only votes

A committee's seeds were dealt ahead, and then every node loses the dealt tables. Each node keeps public data and its
own key. The keys are independent. Here nodes do not talk: in each view a node sends one vote, which it computes from the public data and its own
key. All values are linear in uniform elements of a finite field, as for Shamir sharings. If the votes of any `T` of
`n` nodes open each seed and those of `T - 1` nodes leave it hidden beside the earlier seeds, then the public data holds `n - T` field
elements for each seed. At `n = 3f + 1` and `T = 2f + 1` this is `f` elements a seed, where nodes that talk need
`f/(f + 1)` (`Statement/Lasting.lean`). Entropies are in nats.
-/
noncomputable section
namespace LowerBounds.Votes.Linear
open Classical Finset LowerBounds.Entropy

/-- All randomness: `n` keys of `m` field elements each, and `r` further elements, such as the coins of dealers. A key
is read as the values that it expands to. -/
abbrev Coins (F : Type) (n m r : ℕ) := (Fin n → Fin m → F) × (Fin r → F)

/-- The uniform distribution on a finite set. On `Coins` it makes the keys independent. -/
def uniform (Ω : Type) [Fintype Ω] : Ω → ℝ := fun _ => (Fintype.card Ω : ℝ)⁻¹

/-- A linear scheme for `V` views: the public data, one seed for each view, and the vote of each node in each view. Public
data and votes lie in any vector spaces `X` and `Y`. -/
structure Scheme (F X Y : Type) [Field F] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    (n m r V : ℕ) where
  pub : Coins F n m r →ₗ[F] X
  seed : Fin V → Coins F n m r →ₗ[F] F
  vote : Fin n → Fin V → Coins F n m r →ₗ[F] Y

variable {F X Y : Type} [Field F] [Fintype F] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {n m r V : ℕ} (S : Scheme F X Y n m r V)

/-- What is seen in view `v` once the nodes `Q` have voted: the public data, the seeds of earlier views, and the votes of
`Q` up to view `v`. -/
def Scheme.seen (Q : Finset (Fin n)) (v : Fin V) (u : Coins F n m r) : X × (Fin V → F) × (Fin n → Fin V → Y) :=
  (S.pub u, fun v' => if v' < v then S.seed v' u else 0, fun i v' => if i ∈ Q ∧ v' ≤ v then S.vote i v' u else 0)

/-- **Nodes send only votes.** The public data and a node's own key fix its votes. -/
def Scheme.OnlyVotes : Prop := ∀ i v, Det (S.vote i v) fun u => (S.pub u, u.1 i)

/-- The votes of any `T` nodes open the seed. -/
def Scheme.Opens (T : ℕ) : Prop := ∀ Q v, #Q = T → Det (S.seed v) (S.seen Q v)

/-- **Fresh seeds.** Beside the votes of `T - 1` nodes, the public data and the earlier seeds, a seed keeps its whole entropy. A seed that is hidden, beside
public data and earlier seeds, from `f` keys and
`T - 1 - f` further votes has this property, since keys fix votes. -/
def Scheme.Fresh (T : ℕ) : Prop :=
  ∀ B v, #B = T - 1 → Hc (uniform (Coins F n m r)) (S.seed v) (S.seen B v) = Real.log (Fintype.card F)

/-- **Lasting public data, for nodes that only vote.** The public data has at least `n - T` times the entropy of all seeds. -/
def Claim : Prop :=
  ∀ (F X Y : Type) [Field F] [Fintype F] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    (n m r V T : ℕ) (S : Scheme F X Y n m r V), 1 ≤ T → T ≤ n → S.OnlyVotes → S.Opens T → S.Fresh T →
    ((n : ℝ) - T) * V * Real.log (Fintype.card F) ≤ H (uniform (Coins F n m r)) S.pub

/-- **Numbers.** For 4,000 seeds of 256 bits at 17 of 25 the public data has at least 1,024,000 bytes of entropy. -/
def ClaimBytes : Prop :=
  ∀ (F X Y : Type) [Field F] [Fintype F] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    (m r : ℕ) (S : Scheme F X Y 25 m r 4000), Fintype.card F = 2 ^ 256 → S.OnlyVotes → S.Opens 17 → S.Fresh 17 →
    8 * 1024000 ≤ H (uniform (Coins F 25 m r)) S.pub / Real.log 2

end LowerBounds.Votes.Linear
