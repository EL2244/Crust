import LowerBounds.Epochs.Statement
/-! # Epochs with unequal reads

Theorem 1 (b) of proofs/lower-bounds/epochs.md, part (c) as far as it speaks of one profile, and lines 3 to 7 in the first column of
Table 2. The model is that of `LowerBounds.Epochs`. All epochs have one `T` and `N`. A profile is a list of sizes that the reader may give to the
epochs in any order.

**What lies outside.** The limits of `LowerBounds.Epochs` hold here too. The claims ask each error to be at least 1, as proofs/lower-bounds/epochs.md does, and a form for
the mean square of the error is in `Past/Statement`. They bound the mean over epochs, sets and members, and one epoch may lie under the bound. Parts
read neither the order nor the sizes of earlier epochs, and where sizes differ a scheme that knows the order can go under the bound
(`Witness.fixedOrder`). The bound is the least value if the length of the key is free, and the key that meets it is long. For several
profiles no claim says that the best mean of their sums is attained, but for line 7. The form of the attaining scheme as dealt pieces
is not stated. -/
noncomputable section
namespace LowerBounds.Epochs.Profiles
open Finset
open scoped BigOperators

variable {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {E N T : ℕ}

/-- The sum `∑_e o_k(r_e)²` of a profile. -/
def total (N T : ℕ) (r : Fin E → ℕ) (k : ℕ) : ℝ := ∑ e, o N T (r e) k ^ 2

/-- The value `(1/T + ∑_{k ≥ 1} √(m_k))²`. No set size has an eigenspace above `N / 2`. -/
def value (N T : ℕ) (m : ℕ → ℝ) : ℝ := (1 / T + ∑ k ∈ Icc 1 (N / 2), √(m k)) ^ 2

/-- The error is at least 1 against each reader of the profile `r`, in each order. -/
def Keeps (X : Scheme H (fun _ : Fin E => N) fun _ => T) (r : Fin E → ℕ) : Prop :=
  ∀ (π : Equiv.Perm (Fin E)) (u : Reader (fun _ => N) fun e => r (π e)), 1 ≤ X.error u

/-- **Theorem 1 (b), one profile.** -/
def ClaimOne : Prop :=
  ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (E N T : ℕ) (r : Fin E → ℕ)
    (X : Scheme H (fun _ : Fin E => N) fun _ => T), 1 ≤ E → (∀ e, r e < T) → T ≤ N → Keeps X r →
      value N T (total N T r) ≤ 𝔼 e, X.size e

/-- **Theorem 1 (b), several profiles**: each mean of their sums may stand in the bound. -/
def ClaimMixed : Prop :=
  ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (E N T n : ℕ) (r : Fin n → Fin E → ℕ) (w : Fin n → ℝ)
    (X : Scheme H (fun _ : Fin E => N) fun _ => T), 1 ≤ E → (∀ j e, r j e < T) → T ≤ N → (∀ j, 0 ≤ w j) → ∑ j, w j = 1 →
      (∀ j, Keeps X (r j)) → value N T (fun k => ∑ j, w j * total N T (r j) k) ≤ 𝔼 e, X.size e

/-- **The sums run over eigenspaces alone**: `o_k(r)` is 0 past the last eigenspace on sets of `r`, and equal sizes give `F^(E)`. -/
def ClaimRange : Prop :=
  ∀ N T r : ℕ, r < T → T ≤ N → (∀ k, min r (N - r) < k → k ≤ N / 2 → o N T r k = 0) ∧
    ∀ E, value N T (total N T fun _ : Fin E => r) = many N T r E

/-- **Theorem 1 (c), for one profile.** Some scheme of finite dimension with exact sums keeps 1, and each part meets the bound. Its key has
the squared length `T` times the root of the bound (25 to 38 on lines 3 to 7). -/
def ClaimAttained : Prop :=
  ∀ (E N T : ℕ) (r : Fin E → ℕ), 1 ≤ E → (∀ e, r e < T) → T ≤ N →
    ∃ (n : ℕ) (X : Scheme (EuclideanSpace ℝ (Fin n)) (fun _ : Fin E => N) fun _ => T), (∀ e S, ∑ i ∈ S.1, X.part e S i = X.key) ∧
      Keeps X r ∧ ‖X.key‖ ^ 2 = T * √(value N T (total N T r)) ∧ ∀ e, ∀ p ∈ pairs N T, ‖X.part e p.1 p.2‖ ^ 2 = value N T (total N T r)

/-- One epoch at 16 reads, and `n` more at `r` reads. -/
def beside (n r : ℕ) : Fin (n + 1) → ℕ := Fin.cons 16 fun _ => r

/-- **Table 2, lines 3 to 7 of the first column**, at 17 of 25 and to the nearest digit. In line 7 one scheme bears both profiles at the value
of the first. Twice 2.734, the last line of Table 1 at 16 reads, lies between the bounds for 24 and for 25 epochs at eight reads beside
one at 16, where the key of `ClaimAttained` has a squared length over 39. Line 6 and the first profile of line 7 repeat `F(16)`, which a
sharing that is never refreshed meets. It does not bear the second profile (`Witness.kept`). -/
def ClaimTable : Prop :=
  (∀ n r (f : ℝ), (n, r, f) ∈ [(3, 8, 2.71), (7, 8, 3.29), (7, 12, 4.87), (15, 0, 2.21), (7, 0, 2.21)] →
    |value 25 17 (total 25 17 (beside n r)) - f| < 0.005) ∧
  (∃ (n : ℕ) (X : Scheme (EuclideanSpace ℝ (Fin n)) (fun _ : Fin 8 => 25) fun _ => 17),
    (∀ e S, ∑ i ∈ S.1, X.part e S i = X.key) ∧ Keeps X (beside 7 0) ∧ Keeps X (fun _ => 8) ∧
      ‖X.key‖ ^ 2 = 17 * √(value 25 17 (total 25 17 (beside 7 0))) ∧ ∀ e, X.size e = value 25 17 (total 25 17 (beside 7 0))) ∧
  value 25 17 (total 25 17 (beside 24 8)) ≤ 2 * 2.734 ∧ 2 * 2.734 < value 25 17 (total 25 17 (beside 25 8))

end LowerBounds.Epochs.Profiles
