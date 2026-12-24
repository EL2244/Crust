import LowerBounds.Common.Entropy
/-!
# Seeds that outlast the loss of dealt data

A committee's seeds were dealt ahead, and then every node loses the dealt tables. Each node keeps public data `X` and
its own key. The keys are independent. If any `t` of `n` such nodes, talking as they like, must still open the seeds
`x`, and the seeds are hidden from public data, then the public data is long: `(n - t)/t` times the seeds' entropy.
The value `Z` holds what `f` other parties know, who may be corrupt. At `N = 3f + 1` one has `n = 2f + 1` and
`t = f + 1`: those `f` parties and any `f + 1` more form a quorum. Entropies are in nats.

Any `t` keys fix the seeds, so the left side is at most `n - t` times the entropy of a key. The bound has content where a
key is read as the values that it expands to: with keys of 32 bytes it allows at most 256 bytes at `n = 17`. Hiding that is
only computational, and errors in opening, lie outside.
-/
namespace LowerBounds.Votes.Lasting
open Finset LowerBounds.Entropy

/-- The keys of the parties in `S`. -/
def keysOf {Ω α : Type} {n : ℕ} (K : Fin n → Ω → α) (S : Finset (Fin n)) (ω : Ω) : Fin n → Option α :=
  fun i => if i ∈ S then some (K i ω) else none

/-- **Lasting public data.** -/
def Claim : Prop :=
  ∀ (Ω α β γ δ : Type) [Fintype Ω] (w : Ω → ℝ) (n t : ℕ) (K : Fin n → Ω → α) (Z : Ω → β) (X : Ω → γ) (x : Ω → δ),
    IsProb w → 1 ≤ t → t ≤ n →
    -- the keys are independent given `Z`
    Hc w (keysOf K univ) Z = ∑ i, Hc w (K i) Z →
    -- any `t` keys, with `Z` and the public data, fix the seeds
    (∀ S : Finset (Fin n), S.card = t → Det x fun ω => ((Z ω, X ω), keysOf K S ω)) →
    ((n : ℝ) - t) / t * Hc w x (fun ω => (Z ω, X ω)) ≤ H w X

end LowerBounds.Votes.Lasting
