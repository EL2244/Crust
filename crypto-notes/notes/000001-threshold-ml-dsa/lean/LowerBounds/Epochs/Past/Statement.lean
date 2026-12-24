import LowerBounds.Epochs.Profiles.Statement
/-! # Moves that read earlier sets, and the mean square of the error

The last claim under Corollary 3 of proofs/lower-bounds/epochs.md, and a form of the first inequality and part (b) of Theorem 2 in
proofs/pingo-key-moves.md. The model is that of `LowerBounds.Epochs`. Errors are measured by `μ`, the mean of `σ_u²` over all readers, which is at
least `σ̄²`.

In the first three claims the parts of an epoch may read the sets that the reader took in earlier epochs.
* `ClaimPast`: the budget stands, and equal epochs need at least the factor `E G`.
* `ClaimFixed`: the same for one set of signers in each epoch.
* `ClaimSharp`, beyond the proofs in proofs/lower-bounds/epochs.md: the split stands with the earlier `b_j` added to `b₀`, so `E G` is not the least value. If the parts of each set
  sum to the key, `F^(E)` stands. No claim says that this split is met: for two epochs at 17 of 25 with 16 read the least mean at errors of 1
  or more lies between 4.24 and 4.27.

In the last two claims, which also go beyond that file, parts read no set (`Witness.earlier` shows the need).
* `ClaimSquare`: the split and the factor of Theorem 1 (a) hold with `μ` in place of `σ̄²`.
* `ClaimOrders`: part (b) for one profile asks only that the mean of `σ_u²` over all orders and sets is at least 1.

**What lies outside.** All limits of `LowerBounds.Epochs` hold here too, but, for the first three claims, the one on earlier sets. A coalition that
stays is not bound: a move that reads the first set knows it, and later parts of mean squared length at most 1 keep its error at 1 or more
(`Witness.stays`), which is under a kept sharing where `F(r)` is over 1. Sharings that treat the first set apart are not fresh in the sense of
proofs/refresh-short-shares.md (unchanged by permutations of the parties), and the bound there for a reader that stays on fresh sharings is
not stated. The key, the number of epochs and all sizes are fixed before a set is drawn. The claims bound the mean over readers of
the squared error of the best linear estimate, whose weights follow from second moments of the scheme given the reader's sets. One
reader may err more. The estimate of Theorem 2 in proofs/pingo-key-moves.md, with fixed weights, is not written out, so `ClaimFixed` is weaker than the first
inequality there. The step from parts to pass rates (Theorem 3 of proofs/lower-bounds/local-nonce-sharing.md) is not stated, so neither is the bound on `ln (1/p)`. -/
noncomputable section
namespace LowerBounds.Epochs.Past
open Finset
open scoped BigOperators

/-- One scheme for each reader, on one key. The parts of epoch `e` read only the sets of the epochs before `e`. -/
structure Moving (H : Type) {E : ℕ} (N T r : Fin E → ℕ) where
  key : H
  part : Reader N r → ∀ e, Looks.Sets (N e) (T e) → Fin (N e) → H
  past : ∀ u u' e, (∀ j < e, u j = u' j) → part u e = part u' e

namespace Moving
variable {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {E : ℕ} {N T r : Fin E → ℕ} (X : Moving H N T r)

/-- The scheme that the reader `u` meets. -/
def met (u : Reader N r) : Scheme H N T := ⟨X.key, X.part u⟩

/-- The mean `μ` of `σ_u²`. -/
def meanSquare : ℝ := 𝔼 u, (X.met u).error u ^ 2

/-- The mean `v_e`, also over the readers. -/
def size (e : Fin E) : ℝ := 𝔼 u, (X.met u).size e

end Moving

/-- **Moves that read earlier sets.** -/
def ClaimPast : Prop :=
  (∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (E : ℕ) (N T r : Fin E → ℕ) (X : Moving H N T r),
    Sized N T r → 0 < X.meanSquare → (∀ e, 0 < X.size e) ∧ ∑ e, G (N e) (T e) (r e) / X.size e ≤ 1 / X.meanSquare) ∧
  ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (E N T r : ℕ)
    (X : Moving H (fun _ : Fin E => N) (fun _ => T) fun _ => r), r < T → T ≤ N → X.meanSquare * (E * G N T r) ≤ 𝔼 e, X.size e

/-- **One set of `T` signers in each epoch, with `f` read.** -/
def ClaimFixed : Prop :=
  ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (E T f : ℕ) (X : Moving H (fun _ : Fin E => T) (fun _ => T) fun _ => f),
    1 ≤ E → 1 ≤ f → f < T →
      X.meanSquare ≤ T * (T - f) / (f * (T - 1)) * (1 / E ^ 2) * ∑ e, 𝔼 u, ∑ i, ‖X.part u e ⟨univ, card_fin T⟩ i‖ ^ 2 ∧
      X.meanSquare * (E * f * (T - 1) / ((T - f) * T ^ 2)) ≤ 𝔼 e, X.size e

/-- **The split under moves that read earlier sets**, and **exact sums**. -/
def ClaimSharp : Prop :=
  (∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (E : ℕ) (N T r : Fin E → ℕ) (X : Moving H N T r),
    Sized N T r → 0 < X.meanSquare → ∃ (b₀ : ℝ) (b : ℕ → ℝ), 0 < b₀ ∧ (∀ j, 0 ≤ b j) ∧ b₀ + ∑ j ∈ range E, b j = 1 ∧
      X.meanSquare ≤ b₀ * ‖X.key‖ ^ 2 ∧ ∀ e : Fin E, (b e = 0 → G (N e) (T e) (r e) = 0) ∧
        1 / (T e ^ 2 * (b₀ + ∑ j ∈ range e, b j)) + G (N e) (T e) (r e) / b e ≤ X.size e / X.meanSquare) ∧
  ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (E N T r : ℕ)
    (X : Moving H (fun _ : Fin E => N) (fun _ => T) fun _ => r), 1 ≤ E → r < T → T ≤ N →
      (∀ u e S, ∑ i ∈ S.1, X.part u e S i = X.key) → X.meanSquare * many N T r E ≤ 𝔼 e, X.size e

/-- **The mean square in Theorem 1 (a)**, for parts that read no set. -/
def ClaimSquare : Prop :=
  (∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (E : ℕ) (N T r : Fin E → ℕ) (X : Scheme H N T),
    Sized N T r → 0 < 𝔼 u : Reader N r, X.error u ^ 2 → ∃ b₀ b, Shares N T r b₀ b ∧
      ∀ e, 1 / (T e ^ 2 * b₀) + G (N e) (T e) (r e) / b e ≤ X.size e / 𝔼 u : Reader N r, X.error u ^ 2) ∧
  ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (E N T r : ℕ) (X : Scheme H (fun _ : Fin E => N) fun _ => T),
    1 ≤ E → r < T → T ≤ N → (𝔼 u : Reader (fun _ => N) fun _ => r, X.error u ^ 2) * many N T r E ≤ 𝔼 e, X.size e

/-- **The mean square in Theorem 1 (b)**, for one profile, a uniform order and uniform sets, and parts that read neither. -/
def ClaimOrders : Prop :=
  ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (E N T : ℕ) (r : Fin E → ℕ)
    (X : Scheme H (fun _ : Fin E => N) fun _ => T), 1 ≤ E → (∀ e, r e < T) → T ≤ N →
      1 ≤ 𝔼 π : Equiv.Perm (Fin E), 𝔼 u : Reader (fun _ => N) (fun e => r (π e)), X.error u ^ 2 →
        Profiles.value N T (Profiles.total N T r) ≤ 𝔼 e, X.size e

end LowerBounds.Epochs.Past
