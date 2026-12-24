import Mathlib
/-! # What a signature from the two votes of a view cannot avoid: the short bounds

A finalization that is one stock signature at the moment of finality must open a response from the finalize votes of one
view. Some limits of such designs are short enough to state here.

* **A lasting key needs many secrets for a linear test** (`LinearRelease`). Let the finalize votes open
  `ξ = ⟨φ(c), e⟩` for secrets `e ∈ F^n` prepared ahead and a public map `φ` of the challenge, and release the response
  exactly when `ξ = 0`. A test with nested sets of accepted challenges needs `n` at least one less than the depth of the
  nesting.
* **A lock on keys costs `(f + 1) λ` dimensions a vote** (`LockCost`), when every value is linear in the secrets.
  Theorem 4(c) of proofs/lower-bounds/two-votes.md states it for entropy, and its proof is the chain rule that `LockCost` follows for dimensions. -/
open Finset
open scoped BigOperators
namespace Freshet.Bounds

/-- **Theorem 7(c) of proofs/lower-bounds/two-votes.md.** Take states `e₁, …, e_m ∈ F^n` and challenges whose images `v₁, …, v_m = φ(c₁), …, φ(c_m)` are
such that `e_a` releases on `c_b`, that is `⟨v_b, e_a⟩ = 0`, exactly when `b ≤ a`. Then `n ≥ m - 1`. -/
def LinearRelease : Prop := ∀ (F : Type) [Field F] (n m : ℕ) (v e : Fin m → Fin n → F),
  (∀ a b, (∑ i, v b i * e a i = 0 ↔ b ≤ a)) → m ≤ n + 1

/-! ## What a lock on keys costs (Theorem 4(c) of proofs/lower-bounds/two-votes.md), for votes that are linear in the secrets

Let every value of the protocol be a linear function of one uniform secret vector over a finite field. What a set of values
tells about another is then a matter of dimension: given the values `X`, the values `A` keep
`gain A X = dim(A + X) - dim X` free coordinates, which is their entropy in units of `log |F|`. The quorum lock's rows are
of this kind. -/
section Linear
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
/-- The dimension that the values `A` add to the values `X`. -/
noncomputable def gain (A X : Submodule F V) : ℕ := Module.finrank F ↥(A ⊔ X) - Module.finrank F ↥X
end Linear

/-- **Theorem 4(c).** `N = 3f + 1` parties; public values `P`; party `i` holds a key `K_i`, sends a vote `W_i`, and its state
`S_i` holds both. Let any `T = 2f + 1` votes with the public values give the keys of their voters, and let the states of
`f` parties with `f` further votes leave the key of any other party `λ` dimensions. Then a vote adds at least `(f + 1) λ`
dimensions to the public values and `2f` other votes, and at least `f λ` when the state of one of those `2f` voters is
added. -/
def LockCost : Prop := ∀ (F V : Type) [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  (f lam : ℕ) (P : Submodule F V) (K W S : Fin (3 * f + 1) → Submodule F V),
  (∀ i, K i ≤ S i) → (∀ i, W i ≤ S i) →
  (∀ A : Finset (Fin (3 * f + 1)), A.card = 2 * f + 1 → ∀ i ∈ A, K i ≤ P ⊔ ⨆ j ∈ A, W j) →
  (∀ (B A : Finset (Fin (3 * f + 1))) (j : Fin (3 * f + 1)), B.card ≤ f → A.card ≤ f → j ∉ B →
    lam ≤ gain (K j) (P ⊔ (⨆ b ∈ B, S b) ⊔ ⨆ a ∈ A, W a)) →
  ∀ (i : Fin (3 * f + 1)) (Sv : Finset (Fin (3 * f + 1))), i ∉ Sv → Sv.card = 2 * f →
    (f + 1) * lam ≤ gain (W i) (P ⊔ ⨆ j ∈ Sv, W j) ∧
    ∀ r ∈ Sv, f * lam ≤ gain (W i) (P ⊔ (⨆ j ∈ Sv, W j) ⊔ S r)

end Freshet.Bounds
