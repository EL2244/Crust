import LowerBounds.Looks.Statement
/-! # Epochs add up on all signer sets

Theorem 1 (a) of proofs/lower-bounds/epochs.md, part (c) as far as it speaks of (a), and the figures that follow from (a).

A key lives through `E` epochs. In epoch `e` each set of `T e` among `N e` parties may sign, and each member of each set has one part for that
set, kept for the epoch. A reader draws `r e < T e` parties in each epoch, uniformly and independently of the other epochs. It sees their parts, and exactly the key less the parts of each set. Key and parts
are vectors of a real space with a semidefinite inner product, which is the mean over all coins of a positive form. They do not read
the sets of the reader, so the reader is passive. Nothing else is asked of them, so a refresh or move of any kind may make them.

* `ClaimSplit`, `ClaimBudget` and `ClaimEqual`: the three sentences of Theorem 1 (a).
* `ClaimNumbers`: what proofs/lower-bounds/epochs.md says of `o`, `F` and `G`, and the spectrum of the Johnson graph on sets of `r`.
* `ClaimAttained`: each list of numbers `b` is met by some scheme. So the split is exact, and so is `F^(E)` if the length of the key is free.
  The budget drops the term of `b₀`, so no scheme has equality in it.
* `ClaimTable` and `ClaimLasts`: the lines for `G` and `F` in Table 1, two cells of Table 2, and what they give at 17 of 25.

**What the bound does not bind.** It rests on the differences of all sets (1,081,575 at 17 of 25), exact and free. Caps on releases, noisy
looks (under which `LowerBounds.Looks.ClaimTable` falls to 0.71), jointly secret nonces, keys for a short list of sets, sets of other sizes and
moves that read earlier sets lie outside. So does a coalition that stays: against it one kept sharing has the factor `F(r)` for any number
of epochs. The bounds hold for means over all readers and all signers, and say nothing of one reader or one set.

**What the attaining scheme is.** It is a list of vectors, and no protocol. It stands for an ideal dealer that keeps the key, deals real
Gaussian parts anew in each epoch (735,471 for a party at 17 of 25), and has old parts erased. It is asked to bear `r` reads and no more. Its key
is long, and its reader sees parts and no pieces, so the claim is less than part (c) of Theorem 1.

**What is not stated.** The claims are linear algebra, with real weights that are alike at each coordinate, and no parameter of ML-DSA
enters. That parts are rests or are read off passes, that differences show after many passes, and that a key must stay a hard part away
from a linear estimate (a heuristic) are not stated. Nor are Corollaries 2 and 3, Proposition 4, the figures for one fixed set and the
lines of the tables on keys from seeds. Part (b) is in `Profiles/Statement`, and moves that read earlier sets are in `Past/Statement`. -/
noncomputable section
namespace LowerBounds.Epochs
open Finset
open LowerBounds.Looks (Sets dim factor)
open scoped BigOperators

/-! ## The numbers -/

/-- The pairs `(S, i)` of a set of `T` and a member. -/
def pairs (N T : ℕ) : Finset (Sets N T × Fin N) := {p | p.2 ∈ p.1.1}

/-- The `k`-th eigenspace of the Johnson graph on the sets of `r`, which is the range of `P_k`. Two sets are neighbours if they differ
in one member, and the eigenvalue is `(r - k) (N - r - k) - k`. -/
def space (N r k : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Sets N r)) :=
  Module.End.eigenspace (Matrix.toEuclideanLin (Matrix.of fun U U' : Sets N r => if #(U.1 \ U'.1) = 1 then (1 : ℝ) else 0))
    (((r : ℝ) - k) * (N - r - k) - k)

/-- The vector `a_r` of a pair `(S, i)`: the share of `i` if the members of `S` outside `U` split a unit evenly. -/
def even {N T : ℕ} (r : ℕ) (p : Sets N T × Fin N) : EuclideanSpace ℝ (Sets N r) :=
  WithLp.toLp 2 fun U => if p.2 ∉ U.1 then 1 / (#(p.1.1 \ U.1) : ℝ) else 0

/-- The number `√(d_k / n_r) ‖P_k a_r‖` at one pair, for the dimension `d_k` of space `k` and the number `n_r` of sets of `r`. -/
def oAt {N T : ℕ} (r k : ℕ) (p : Sets N T × Fin N) : ℝ := √(dim N k / N.choose r) * ‖(space N r k).starProjection (even r p)‖

/-- The number `o_k(r)`. All pairs give the same value (`ClaimNumbers`), and the mean only names it. -/
def o (N T r k : ℕ) : ℝ := 𝔼 p ∈ pairs N T, oAt r k p

/-- `F(r)`, the factor of one epoch. -/
def F (N T r : ℕ) : ℝ := (∑ k ∈ Icc 0 (min r (N - r)), o N T r k) ^ 2

/-- `G(r)`, what each epoch adds. -/
def G (N T r : ℕ) : ℝ := (∑ k ∈ Icc 1 (min r (N - r)), o N T r k) ^ 2

/-- `F^(E)`, the factor of `E` equal epochs. -/
def many (N T r E : ℕ) : ℝ := (1 / T + √(E * G N T r)) ^ 2

/-! ## The model -/

/-- The key `s` and the parts `x^e_{S,i}`. Only parts with `i ∈ S` are read. -/
structure Scheme (H : Type) {E : ℕ} (N T : Fin E → ℕ) where
  key : H
  part : ∀ e, Sets (N e) (T e) → Fin (N e) → H

/-- A reader `u = (U_1, …, U_E)`. The uniform mean over readers draws the sets independently. -/
abbrev Reader {E : ℕ} (N r : Fin E → ℕ) := ∀ e, Sets (N e) (r e)

namespace Scheme
variable {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {E : ℕ} {N T r : Fin E → ℕ} (X : Scheme H N T)

/-- What a reader sees: the parts of its parties, and the key less the parts of each set. -/
def seen (u : Reader N r) : Set H :=
  {x | ∃ e S, (∃ i ∈ S.1 ∩ (u e).1, x = X.part e S i) ∨ x = X.key - ∑ i ∈ S.1, X.part e S i}

/-- The error `σ_u` of the best linear estimate of the key. -/
def error (u : Reader N r) : ℝ := Metric.infDist X.key (Submodule.span ℝ (X.seen u))

/-- The mean error `σ̄`. -/
def meanError (r : Fin E → ℕ) : ℝ := 𝔼 u : Reader N r, X.error u

/-- The mean `v_e` of the squared lengths of the parts of epoch `e`. -/
def size (e : Fin E) : ℝ := 𝔼 p ∈ pairs (N e) (T e), ‖X.part e p.1 p.2‖ ^ 2

end Scheme

/-- The sizes of all epochs are in order. -/
def Sized {E : ℕ} (N T r : Fin E → ℕ) : Prop := ∀ e, r e < T e ∧ T e ≤ N e

/-- Numbers `b₀ + ∑ b_e ≤ 1`. No term divides by zero: `b_e` is 0 only where `G_e` is 0, and then the term `G_e / b_e` is 0. -/
def Shares {E : ℕ} (N T r : Fin E → ℕ) (b₀ : ℝ) (b : Fin E → ℝ) : Prop :=
  0 < b₀ ∧ (∀ e, 0 ≤ b e ∧ (b e = 0 → G (N e) (T e) (r e) = 0)) ∧ b₀ + ∑ e, b e ≤ 1

/-! ## The claims -/

/-- **Theorem 1 (a), the split.** Beyond the theorem in proofs/lower-bounds/epochs.md, `b₀` is at least `σ̄² / ‖s‖²`, so a short key leaves less for the epochs. -/
def ClaimSplit : Prop :=
  ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (E : ℕ) (N T r : Fin E → ℕ) (X : Scheme H N T),
    Sized N T r → 0 < X.meanError r → ∃ b₀ b, Shares N T r b₀ b ∧ X.meanError r ^ 2 ≤ b₀ * ‖X.key‖ ^ 2 ∧
      ∀ e, 1 / (T e ^ 2 * b₀) + G (N e) (T e) (r e) / b e ≤ X.size e / X.meanError r ^ 2

/-- **Theorem 1 (a), the budget**: `∑ G_e / v_e ≤ 1 / σ̄²`, where no `v_e` is 0. -/
def ClaimBudget : Prop :=
  ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (E : ℕ) (N T r : Fin E → ℕ) (X : Scheme H N T),
    Sized N T r → 0 < X.meanError r →
      (∀ e, 0 < X.size e) ∧ ∑ e, G (N e) (T e) (r e) / X.size e ≤ 1 / X.meanError r ^ 2

/-- **Theorem 1 (a), equal epochs**: the mean of the `v_e` is at least `σ̄² F^(E)`. -/
def ClaimEqual : Prop :=
  ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (E N T r : ℕ) (X : Scheme H (fun _ : Fin E => N) fun _ => T),
    1 ≤ E → r < T → T ≤ N → X.meanError (fun _ => r) ^ 2 * many N T r E ≤ 𝔼 e, X.size e

/-- **The numbers.** The eigenspaces have the dimensions `d_k` and fill the space. All pairs give one `o_k`, and `o_0 = 1/T`. One epoch
has the factor `F`, which is that of Theorem B1 at `r = T - 1`. `G` is 0 just if nobody is read, and has a closed form at `N = T`. -/
def ClaimNumbers : Prop :=
  ∀ N T r : ℕ, r < T → T ≤ N →
    (∀ k ≤ min r (N - r), Module.finrank ℝ (space N r k) = dim N k) ∧ ⨆ k ≤ min r (N - r), space N r k = ⊤ ∧
    (∀ k, ∀ p ∈ pairs N T, oAt r k p = o N T r k) ∧ o N T r 0 = 1 / T ∧ many N T r 1 = F N T r ∧
    (∀ p ∈ pairs N T, F N T (T - 1) = factor p.1 p.2) ∧ (G N T r = 0 ↔ r = 0) ∧
    G T T r = r * (T - 1) / ((T - r) * T ^ 2)

/-- **Theorem 1 (c), for (a).** For all numbers `b` some scheme of finite dimension with exact sums keeps an error of at least 1 against
each reader, has a key of squared length `1 / b₀`, and meets the split with equality at each part. For equal epochs some such scheme has
each error equal to 1 and each part of squared length `F^(E)`, on a key of squared length `1 + T √(E G)` (25 for one epoch at 16 of 25 read). -/
def ClaimAttained : Prop :=
  (∀ (E : ℕ) (N T r : Fin E → ℕ) (b₀ : ℝ) (b : Fin E → ℝ), Sized N T r → Shares N T r b₀ b →
    ∃ (n : ℕ) (X : Scheme (EuclideanSpace ℝ (Fin n)) N T), (∀ e S, ∑ i ∈ S.1, X.part e S i = X.key) ∧
      (∀ u : Reader N r, 1 ≤ X.error u) ∧ ‖X.key‖ ^ 2 = 1 / b₀ ∧
      ∀ e, ∀ p ∈ pairs (N e) (T e), ‖X.part e p.1 p.2‖ ^ 2 = 1 / (T e ^ 2 * b₀) + G (N e) (T e) (r e) / b e) ∧
  ∀ E N T r : ℕ, 1 ≤ E → r < T → T ≤ N →
    ∃ (n : ℕ) (X : Scheme (EuclideanSpace ℝ (Fin n)) (fun _ : Fin E => N) fun _ => T), (∀ e S, ∑ i ∈ S.1, X.part e S i = X.key) ∧
      (∀ u : Reader (fun _ => N) fun _ => r, X.error u = 1) ∧ ‖X.key‖ ^ 2 = 1 + T * √(E * G N T r) ∧
      ∀ e, ∀ p ∈ pairs N T, ‖X.part e p.1 p.2‖ ^ 2 = many N T r E

/-- `T`, `N`, `r`, and the printed values of `G(r)` and `F(r)`. -/
def columns : List (ℕ × ℕ × ℕ × ℝ × ℝ) :=
  [(17, 25, 16, 2.039, 2.210), (17, 25, 15, 1.029, 1.152), (17, 25, 12, 0.290, 0.356), (17, 25, 8, 0.087, 0.125),
   (17, 25, 4, 0.024, 0.046), (17, 25, 0, 0, 0.003), (13, 19, 12, 1.832, 2.047), (13, 19, 9, 0.332, 0.426), (13, 19, 6, 0.104, 0.160)]

/-- **Table 1**, the lines for `G` and `F`, and **Table 2**, the first column for two and four epochs at 16 reads, to the nearest digit. -/
def ClaimTable : Prop :=
  (∀ T N r g f, (T, N, r, g, f) ∈ columns → |G N T r - g| < 0.0005 ∧ |F N T r - f| < 0.0005) ∧
    |many 25 17 16 2 - 4.32| < 0.005 ∧ |many 25 17 16 4 - 8.49| < 0.005

/-- **How long parts of squared length 2.74 last** at 17 of 25, in units of the mean error that they keep. `F^(E)` reaches 2.74 at
`E = 1.25`, 8.8 and 29 for 16, 12 and 8 reads, so they last at most 1, 8 and 29 whole epochs. The scheme of `ClaimAttained` meets these counts on a
long key (squared length 25 to 28), and it is asked to bear only this number of reads. The number 2.74 is tied to no key here. -/
def ClaimLasts : Prop :=
  ∀ r L (x δ : ℝ), (r, L, x, δ) ∈ [(16, 1, 1.25, 0.005), (12, 8, 8.8, 0.05), (8, 29, 29, 0.5)] →
    |(√2.74 - 1 / 17) ^ 2 / G 25 17 r - x| < δ ∧ many 25 17 r L ≤ 2.74 ∧
    ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (E : ℕ) (X : Scheme H (fun _ : Fin E => 25) fun _ => 17) (ρ : ℝ),
      0 < ρ → ρ ≤ X.meanError (fun _ => r) → 𝔼 e, X.size e ≤ 2.74 * ρ ^ 2 → E ≤ L

end LowerBounds.Epochs
