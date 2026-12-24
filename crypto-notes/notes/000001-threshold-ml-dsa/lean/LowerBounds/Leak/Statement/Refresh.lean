import LowerBounds.Leak.Statement
/-! # Refreshed short shares grow

A refresh of Shamir shares is free: `T - 1` shares of any number of sharings show nothing. Short additive shares differ.
An adversary who holds all shares but one in an epoch has an estimate of the key whose error is the missing share. If
it picks the missing party at random in each epoch, these errors are centred given the past, whatever the refresh does, and
they average out. So the mean square of a share must grow in proportion to the number of epochs. -/
noncomputable section
namespace LowerBounds.Leak
open Classical Finset Common
open scoped NNReal

variable {α : Type} {T n : ℕ}

/-- The estimate after the epochs in `L`. In an epoch with data `a` the adversary misses party `h`, and sums the other
shares. This sum has mean `(T - 1)/T` times the key, so the mean over epochs is scaled back and rounded. -/
def pooled (share : α → Fin T → Fin n → ℝ) (L : List (α × Fin T)) : Fin n → ℤ :=
  fun i => round (T / (T - 1) * (L.map fun p => ∑ j ∈ univ.erase p.2, share p.1 j i).sum / L.length : ℝ)

/-- **Refresh.** In each of `E` epochs the shares are made by any rule, from any state, which may depend on who was missed
before. They sum to `s`, have size at most `B`, and at each coefficient the mean of their squares over the parties is always at most `v`. A mobile
adversary that misses one uniform party in each epoch finds `s`, but for the chance on the right. (A public term of the
sharing can be added to each share in equal parts, and real shares are allowed.) -/
def Refresh : Prop :=
  ∀ (T n E : ℕ) [NeZero T] (v B : ℝ) (St α : Type) (P : Signer St α (Fin T)) (st : St) (share : α → Fin T → Fin n → ℝ)
    (s : Fin n → ℤ), 2 ≤ T → 0 < E → 0 < v → (∀ a i, ∑ j, share a j i = s i) → (∀ a j i, |share a j i| ≤ B) →
    (∀ a i, ∑ j, share a j i ^ 2 ≤ T * v) →
    (P.run (unif (Fin T)) E st).toOuterMeasure {L | pooled share L ≠ s}
      ≤ ENNReal.ofReal (2 * n * Real.exp (-(E * (1 - 1 / T) ^ 2) / (8 * v + 4 * B)))

end LowerBounds.Leak
