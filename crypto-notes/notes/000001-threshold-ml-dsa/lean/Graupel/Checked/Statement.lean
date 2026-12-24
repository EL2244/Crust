import Mathlib

/-!
# The checked form: one-time keys

The form with no lock opens n components L α of a list α of hidden one-time keys, for a public
integer matrix L that is invertible mod p, and the same components of α · v. It tests
(L α) · v' = (L α) · v mod p ^ e, where v is the true statistic and v' the value that the
coordinator returned. All errors that corrupt parties add are fixed before α shows. With
δ = v - v', the test then passes only if (L α) i · δ = t i for values t i that do not depend on α.

This file bounds the chance of that event, and holds no game. Three things are left to section 3 of security/generator-lock.md: the draws ω are uniform only
after the step on the generator, they are independent of v,
and δ and t are fixed before α shows. The bound m for the real keys (484,321,864 of 769 ^ 4 points,
a chance of 2 ^ (-9.496)) and the rank of the real L mod p are computed outside Lean. The design has
p = 769, e = 4 and n = 21.
-/

namespace Graupel.Checked

/-- Each key is K ω for a uniform ω in a finite set, and n keys are drawn independently. If no
residue mod the prime p is taken by more than m points ω, L is invertible mod p, and δ is not 0 mod p ^ e,
then at most m ^ n of the |Ω| ^ n draws pass the test. -/
def OneTimeKeyClaim : Prop :=
  ∀ (p e n m : ℕ), p.Prime → ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (K : Ω → ℤ),
    (∀ r : ℤ, (Finset.univ.filter fun ω => (p : ℤ) ∣ K ω - r).card ≤ m) →
    ∀ (L : Matrix (Fin n) (Fin n) ℤ), ¬ (p : ℤ) ∣ L.det →
    ∀ (δ : ℤ) (t : Fin n → ℤ), ¬ (p : ℤ) ^ e ∣ δ →
    (Finset.univ.filter fun ω : Fin n → Ω =>
      ∀ i, (p : ℤ) ^ e ∣ (L.mulVec fun j => K (ω j)) i * δ - t i).card ≤ m ^ n

end Graupel.Checked
