import LowerBounds.Common.Entropy

/-!
# Stores of pair products

Any dealt store, linear or not, that gives each pair of parties additive shares of the product of their secrets, and
hides each secret from `T - 1` others, holds `T` residues of entropy at each party. This count holds the party's own secret.
So at 17 of 25 it is 16 residues beside the secret, against 20 in the least linear store.

The claim is over any finite commutative ring `R`. One slot modulo `P` is `R = ZMod P`. For `q` slots take
`R = Fin q → ZMod P`: products are taken slot by slot, the secrets of all slots are hidden together, and the count is
`q T` residues. The dealing lies on a finite probability space. Hiding is exact, against unbounded parties.
-/

noncomputable section

namespace LowerBounds.CoinStores

open Finset LowerBounds.Entropy

/-- A store of pair products on the probability space `Ω` with weights `w`. Each party reads its secret and its share
toward each partner from its own store. -/
structure PairStore (R : Type) [CommRing R] (N : ℕ) {Ω : Type} (w : Ω → ℝ) where
  /-- the values that the store of a party can take -/
  K : Fin N → Type
  /-- the store of each party -/
  store : Ω → ∀ i, K i
  /-- the secret `x i` -/
  secret : ∀ i, K i → R
  /-- the share `σ i j` that party `i` holds toward `j` -/
  share : ∀ i, Fin N → K i → R
  products : ∀ ω, w ω ≠ 0 → ∀ i j, i ≠ j →
    share i j (store ω i) + share j i (store ω j) = secret i (store ω i) * secret j (store ω j)

/-- Each secret is uniform given the stores of any `t` other parties. -/
def PairStore.Hides {R : Type} [CommRing R] [Fintype R] {N : ℕ} {Ω : Type} [Fintype Ω] {w : Ω → ℝ}
    (s : PairStore R N w) (t : ℕ) : Prop :=
  ∀ (h : Fin N) (C : Finset (Fin N)), h ∉ C → C.card = t → ∀ a k,
    mass w (fun ω => (s.secret h (s.store ω h), fun i : C => s.store ω i)) (a, k) =
      mass w (fun ω (i : C) => s.store ω i) k / Fintype.card R

/-- **Proposition 5 of proofs/lower-bounds/coin-stores.md.** For each party `h` and each set `D` of `T - 1` partners, the secret of `h` and its shares toward
`D` are uniform and independent: each list of `T` values has chance `|R|^-T`. So each store has entropy at least
`T log |R|`, and no value of it has chance over `|R|^-T`. -/
def PairsClaim : Prop :=
  ∀ (R : Type) [CommRing R] [Fintype R] (N T : ℕ) (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (s : PairStore R N w),
    IsProb w → 1 ≤ T → T ≤ N → s.Hides (T - 1) → ∀ h : Fin N,
      (∀ D : Finset (Fin N), h ∉ D → D.card = T - 1 → ∀ (a : R) (z : D → R),
        mass w (fun ω => (s.secret h (s.store ω h), fun j : D => s.share h j (s.store ω h))) (a, z) =
          1 / (Fintype.card R : ℝ) ^ T) ∧
      T * Real.log (Fintype.card R) ≤ H w (fun ω => s.store ω h) ∧
      ∀ k, mass w (fun ω => s.store ω h) k ≤ 1 / (Fintype.card R : ℝ) ^ T

end LowerBounds.CoinStores

end
