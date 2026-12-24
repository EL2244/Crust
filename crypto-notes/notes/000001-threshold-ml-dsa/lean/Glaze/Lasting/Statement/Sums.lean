import Mathlib

/-!
# What a passed column test fixes

This is the second claim of part (c) of Lemma 1 on the lasting pool, for one corrupt prover and one honest verifier. A
*row* holds `k` values at `k` points and is committed at `2k - 1 + d` columns. The commitment of a corrupt prover gives a
vector on the columns for each row and cover, which need not be a polynomial. The claim says that off at most `d` known
columns these vectors still fix one value for each place of a row and one sum for a cover, before any weights show.

What the model takes and leaves.
* The hash of a column test is read as the list of values on which it was made, one for each column.
* The key of the verifier on a row is its digit times the vector, less a tag that does not read the digit.
* That lasting rows equal their polynomials off the known columns is a premise where it is used. Lemma T (d) of proofs/glaze-lasting-pool-setup.md gives it.
* Where two sums open under one hash, the claim serves each, with `G` cut by the sets of the other.
* `PassedClaim` in `Statement.Columns` gives the two premises on `G` in a play.
* Not in this file: that covers with a given sum exist and hide, and pads (`Falls` has these on ideal leaves and edges). That an honest prover passes one column is a witness.
-/

noncomputable section

namespace Glaze.Lasting

open Finset Polynomial
open scoped Classical

/-- The digits at which a column passes. The prover handed over the value `R` of its polynomial at this column and hashed
`y`. The like sums of vectors and tags are `U` and `tag`, so the like sum of keys at the digit `δ` is `ι δ U - tag`. -/
def passing {F Digit : Type} [Field F] [Fintype Digit] (ι : Digit → F) (R U tag y : F) : Finset Digit :=
  univ.filter fun δ => y = ι δ * R - (ι δ * U - tag)

/-- **Lemma 1 (c), second claim.** Let digits differ in the field, and points and columns too. For each set `J` of at most `d` columns
there are a value `val U p` for each vector `U` and point `p`, and a sum `cov U` for each vector, with three properties.
* If `U` equals a polynomial of degree below `k` off `J`, then `val` gives its values at the points. So it gives the true
  values of a lasting row.
* If `U` equals a polynomial of degree below `2k - 1` off `J`, then `cov` gives its sum over the points.
* Take any rows, cover, weights `W` of degree below `k` and handed polynomial `R` of degree below `2k - 1`. Let `G` hold the
  digits that fit before the test. If the test passes and `J` holds the columns then known, the sum of `R` over the points is
  the weighted sum of the values plus the sum of the cover. -/
def SumClaim : Prop :=
  ∀ (F Digit : Type) [Field F] [Fintype Digit] (ι : Digit → F) (k d : ℕ) (pt : Fin k → F) (col : Fin (2 * k - 1 + d) → F),
    Function.Injective ι → Function.Injective pt → Function.Injective col →
    ∀ J : Finset (Fin (2 * k - 1 + d)), J.card ≤ d →
      ∃ (val : (Fin (2 * k - 1 + d) → F) → Fin k → F) (cov : (Fin (2 * k - 1 + d) → F) → F),
        (∀ U (S : F[X]), S.degree < k → (∀ c ∉ J, U c = S.eval (col c)) → ∀ p, val U p = S.eval (pt p)) ∧
        (∀ U (M : F[X]), M.degree < (2 * k - 1 : ℕ) → (∀ c ∉ J, U c = M.eval (col c)) → cov U = ∑ p, M.eval (pt p)) ∧
        ∀ (Row : Type) [Fintype Row] (U tag : Row → Fin (2 * k - 1 + d) → F) (U₀ tag₀ y : Fin (2 * k - 1 + d) → F)
          (W : Row → F[X]) (R : F[X]) (Δ : Fin (2 * k - 1 + d) → Digit) (G : Fin (2 * k - 1 + d) → Finset Digit),
          (∀ r, (W r).degree < k) → R.degree < (2 * k - 1 : ℕ) →
          let pass := fun c => passing ι (R.eval (col c)) (U₀ c + ∑ r, (W r).eval (col c) * U r c)
            (tag₀ c + ∑ r, (W r).eval (col c) * tag r c) (y c)
          (∀ c, Δ c ∈ G c ∩ pass c) → (∀ c, (G c ∩ pass c).card = 1 → c ∈ J) →
          ∑ p, R.eval (pt p) = ∑ r, ∑ p, (W r).eval (pt p) * val (U r) p + cov U₀

/-- **A column test names all digits, one or none.** Where `R` equals the like sum of vectors the verdict reads no digit,
and elsewhere it fits one digit at most. -/
def PassingClaim : Prop :=
  ∀ (F Digit : Type) [Field F] [Fintype Digit] (ι : Digit → F) (R U tag y : F), Function.Injective ι →
    (R = U → passing ι R U tag y = if y = tag then univ else ∅) ∧ (R ≠ U → (passing ι R U tag y).card ≤ 1)

end Glaze.Lasting

end
