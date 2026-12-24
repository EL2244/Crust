import Common.MLDSA
/-! # One nonce under two challenges gives the key

Two responses `z = y + c s` and `z' = y + c' s` on one nonce differ by `(c - c') s`. Since `X^256 + 1` is irreducible over the
rationals, each nonzero element of the ring has an inverse there, so one linear system of size 256 gives `s`. -/
noncomputable section
namespace LowerBounds.Copies
open Classical Common Matrix Finset

/-- The matrix of multiplication by `a` in `S[X]/(X^256 + 1)`, on vectors of coefficients. -/
def negacyclic {S : Type} [CommRing S] (a : Fin 256 → ℤ) : Matrix (Fin 256) (Fin 256) S :=
  fun k e => if e ≤ k then a (k - e) else -a (k - e)

/-- Division by the ring element `a`: each element of `d` times the inverse of the matrix of `a`. -/
def divide {S : Type} [CommRing S] {n : ℕ} (a : Fin 256 → ℤ) (d : Vec n S) : Vec n S :=
  fun i => ((negacyclic a)⁻¹ *ᵥ fun e => d (finProdFinEquiv (i.divNat, e))) i.modNat

/-- The attack on two responses over the integers: divide their difference by `c - c'` over the rationals. -/
def extract {n : ℕ} (c c' : Fin 256 → ℤ) (z z' : Vec n ℤ) : Vec n ℚ := divide (c - c') fun i => ((z i - z' i : ℤ) : ℚ)

/-- The attack on two responses modulo `q`: lift their difference to centred integers, then divide as before. -/
def extractMod {n : ℕ} (c c' : Fin 256 → ℤ) (z z' : Vec n Fq) : Vec n ℚ :=
  divide (c - c') fun i => (centred (z - z') i : ℚ)

/-- **Over the integers**, any two distinct challenges on one nonce give the secret. -/
def NonceInt : Prop :=
  ∀ (n : ℕ) (c c' : Fin 256 → ℤ) (y s : Vec n ℤ), c ≠ c' →
    extract c c' (y + scale c s) (y + scale c' s) = fun i => (s i : ℚ)

/-- **Modulo `q`, for a short secret**, there is no exception either. The nonce is any vector modulo `q`. The challenges
have absolute sums at most 49, as those of ML-DSA-65 do, and the secret's coefficients may be as large as 42,757, where
the standard's are at most 4. -/
def NonceShort : Prop :=
  ∀ (n : ℕ) (c c' : Fin 256 → ℤ) (y : Vec n Fq) (s : Vec n ℤ), c ≠ c' → ∑ k, |c k| ≤ 49 → ∑ k, |c' k| ≤ 49 →
    size s ≤ 42757 → extractMod c c' (y + scale c (modq s)) (y + scale c' (modq s)) = fun i => (s i : ℚ)

/-- **Modulo `q`, for any share** such as a Shamir share, the two responses fix the share exactly when `c - c'` has no root
among the 256 roots of `X^256 + 1` modulo `q`, which are the odd powers of 1753. Then division modulo `q` finds it. -/
def NonceShare : Prop :=
  ∀ (n : ℕ) (c c' : Fin 256 → ℤ), 0 < n →
    let free := ∀ m : Fin 256, ∑ k : Fin 256, ((c k - c' k : ℤ) : Fq) * 1753 ^ ((2 * m.val + 1) * k.val) ≠ 0
    (free ↔ Function.Injective fun s : Vec n Fq => scale c s - scale c' s) ∧
    (free → ∀ y s : Vec n Fq, divide (c - c') ((y + scale c s) - (y + scale c' s)) = s)
end LowerBounds.Copies
