import Graupel.Reshare.Statement.Range
/-! # Graupel's resharing: coefficients, slots and sharings

The terms in which the claims on the three encryptions of zero are stated. -/
noncomputable section
namespace Graupel.Proof.Bind
open Classical Finset Polynomial Graupel.Reshare.Range
open Common (unif each)
open scoped ENNReal

/-- The Euclidean norm of a vector of integer coefficients. -/
def norm (v : Coefficients) : ℝ := √(∑ k, (v k : ℝ) ^ 2)
/-- The 15,360 coefficients of a ring element modulo `Q`. The map inverts a bijection, and it equals the map
`coefficients` that the protocol reads (Tied in Sound). -/
def coefs : RQ → Fin 15360 → ZMod Q := Function.invFun RQ.ofCoefficients
/-- The ring homomorphisms from `RQ` to the integers modulo prime `i`. Each prime has 15,360 of them. They are the entries
of the specification's evaluation form (by hand; no claim states this). -/
abbrev Slot (i : Fin 6) := RQ →+* ZMod (primes i)
/-- A uniform element of the ring modulo `Q`. -/
def half : PMF RQ := RQ.ofCoefficients <$> unif (Fin 15360 → ZMod Q)
/-- Each centred coefficient of `x` is smaller than `B` in size. -/
def Small (B : ℕ) (x : RQ) : Prop := ∀ k, Under B (coefs x k)
/-- Some multiple of `x` by 1 to 64 has all coefficients under `B`. Used in the proofs alone. -/
def Multiple (B : ℕ) (x : RQ) : Prop := ∃ d : ℕ, 1 ≤ d ∧ d ≤ 64 ∧ Small B (d * x)

/-- The values `f i` at the points of `H` lie on one polynomial of degree below `t` with the value `a` at 0. In the rings
modulo `Q`, this holds for all values and every `a` if `H` has fewer than `t` points and all of them lie among 1 to
128. -/
def Shares {K : Type} [CommRing K] (t : ℕ) (H : Finset ℕ) (f : ℕ → K) (a : K) : Prop :=
  ∃ p : K[X], p.natDegree < t ∧ p.eval 0 = a ∧ ∀ i ∈ H, p.eval (i : K) = f i

/-- An ideal that holds a nonzero element with coefficients at most M has index at most (κ M)^15360. Used in the proofs
alone. -/
def GapAt (κ : ℝ) : Prop := ∀ (I : Ideal RingOk) (v : Coefficients) (M : ℕ), v ≠ 0 → RingOk.element v ∈ I → (∀ k, |v k| ≤ M) →
  Finite (RingOk ⧸ I) ∧ (Nat.card (RingOk ⧸ I) : ℝ) ≤ (κ * M) ^ 15360

end Graupel.Proof.Bind
