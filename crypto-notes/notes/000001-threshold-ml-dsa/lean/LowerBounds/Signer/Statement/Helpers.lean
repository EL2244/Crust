import Mathlib
/-! # Helpers cannot agree on a lost point

A restarted party asks its `3f` helpers for a point that it has lost. Nobody has kept anything that checks the point or
the shared value. So the claims cover nonces and masks that nothing checks yet, and they leave out points of the key,
which its public key checks. Helper `i` holds the value at its place `x i` of a polynomial of degree at most `f`. The
shared value is the value at 0, and the lost point is the value at the place `t`. Up to `f` helpers are corrupt and
may act as if they held other values. -/
noncomputable section
namespace LowerBounds.Signer.Helpers
open Finset Polynomial

variable {F P : Type} [Field F] [DecidableEq P] (f : ℕ) (x : P → F)

/-- The answers `a` can come from the polynomial `u` when the helpers of `K` are corrupt. -/
def Explains (a : P → F) (K : Finset P) (u : F[X]) : Prop :=
  #K ≤ f ∧ u.natDegree ≤ f ∧ ∀ i ∉ K, a i = u.eval (x i)

/-- The false polynomial. It agrees with `u` at the places of `H` and exceeds it by `d` at `t`. The added term does not
read `u`, so a helper gets its false value from its own true value and public data. -/
def shifted (H : Finset P) (t : F) (u : F[X]) (d : F) : F[X] :=
  u + C (d / ∏ i ∈ H, (t - x i)) * ∏ i ∈ H, (X - C (x i))

/-- The helpers of `K` answer on `u'`, and the others on `u`. -/
def answers (K : Finset P) (u u' : F[X]) (i : P) : F := if i ∈ K then u'.eval (x i) else u.eval (x i)

/-- **A tie.** The helpers form three sets `K`, `H`, `H'` of `f` each, and `K` is corrupt. For any offset `d`, the
helpers of `K` answer on a polynomial that passes through the points of `H` and moves the lost point by `d`. They
choose the offset, and do not know the point. Then the `2f` answers of `K` and `H` agree on the false polynomial, and
all `3f` answers are those of a run in which it is the true one and `H'` is corrupt. A public check of the shared value
ends the tie. -/
def Tie : Prop :=
  ∀ (F P : Type) [Field F] [Fintype P] [DecidableEq P] (f : ℕ) (x : P → F) (t : F) (K H H' : Finset P) (u : F[X])
    (d : F), #K = f → #H = f → #H' = f → K ∪ H ∪ H' = univ → (∀ i ∈ H, x i ≠ t) → u.natDegree ≤ f →
    let u' := shifted x H t u d
    let a := answers x K u u'
    u'.eval t = u.eval t + d ∧ Explains f x a K u ∧ Explains f x a H' u'

/-- **No rule.** Take any two shared values `s ≠ s'`, such as two short ones. One list of values of `3f` helpers fits two
polynomials with these shared values and with different points at `t`. So a rule that draws the lost point from this
list, with any coins, is right with chance at most 1/2 in one of the two cases.

The claim holds no protocol. Its reading for protocols is this: if these values are the helpers' only private inputs,
and corrupt helpers run the honest code on false values, the result is such a rule. -/
def NoRule : Prop :=
  ∀ (F P : Type) [Field F] [Fintype P] (f : ℕ) (x : P → F) (t s s' : F), s ≠ s' → Fintype.card P = 3 * f →
    (∀ i, x i ≠ t) → (∀ i, x i ≠ 0) → ∃ a K u K' u', Explains f x a K u ∧ Explains f x a K' u' ∧
      u.eval 0 = s ∧ u'.eval 0 = s' ∧ u.eval t ≠ u'.eval t ∧
      ∀ rule : (P → F) → PMF F, rule a (u.eval t) ≤ 1 / 2 ∨ rule a (u'.eval t) ≤ 1 / 2

end LowerBounds.Signer.Helpers
