import Mathlib
/-! # The dispersed signer: windows

The decryption key stands in the top coefficients of the sharings. A window is a set of `f + 1` neighbouring answers, and
its weights are a divided difference with the denominators cleared. The claims are Lemma 1 of proofs/generic-dispersed.md and the bounds on `W` and `Γ` after it, with two figures
at 17 of 25. Parties count from 0 here. -/
namespace LowerBounds.Generic.Dispersed
open Finset

/-- The node of party `i` among `N`: consecutive integers around zero. -/
def node (N : ℕ) (i : Fin N) : ℤ := (i.val : ℤ) - (N / 2 : ℕ)
/-- `h_j(A)`: the sum of all monomials of degree `j` in the members of `A`. -/
noncomputable def hom (A : Finset ℤ) (j : ℕ) : ℤ := ∑ e ∈ A.piAntidiag j, ∏ a ∈ A, a ^ e a
/-- `π_a`: the product of the differences from `a` to the other members of `A`. -/
def gaps (A : Finset ℤ) (a : ℤ) : ℤ := ∏ k ∈ A.erase a, (a - k)
/-- `D_A`: the least common multiple of the sizes of the `π_a`. -/
def clear (A : Finset ℤ) : ℕ := A.lcm fun a => (gaps A a).natAbs
/-- `w_a = D_A / π_a`, an exact quotient. -/
def weight (A : Finset ℤ) (a : ℤ) : ℤ := clear A / gaps A a

section Sorted
variable {N f g : ℕ} (a : Fin (f + g) → Fin N)
/-- The places `r, …, r + f` in a list of `f + g` parties. -/
def places (f : ℕ) (r : Fin g) : Finset (Fin (f + g)) := {t | r.val ≤ t.val ∧ t.val ≤ r.val + f}
/-- The window `A_r`: the nodes of the parties at these places. -/
def window (r : Fin g) : Finset ℤ := (places f r).image fun t => node N (a t)
/-- The matrix `Θ`. -/
noncomputable def theta : Matrix (Fin g) (Fin g) ℤ := fun r j => clear (window a r) * hom (window a r) j
end Sorted

/-- `W` bounds the sum of the sizes of the weights on each window of each `f + g` parties among `N`, sorted by node. -/
def Widest (N f g W : ℕ) : Prop := ∀ a : Fin (f + g) → Fin N, StrictMono a → ∀ r : Fin g,
  ∑ x ∈ window a r, (weight (window a r) x).natAbs ≤ W
/-- The integer by which the monomial `X^(f + j)` passes its interpolant on `D` at the node of `i`. -/
noncomputable def shift {N : ℕ} (D : Finset (Fin N)) (i : Fin N) (j : ℕ) : ℤ :=
  (∏ k ∈ D, (node N i - node N k)) * hom ((insert i D).image (node N)) j
/-- `Γ`. The first factor is `(N - 1)! / (N - 1 - f)!`. -/
def spread (N f g : ℕ) : ℕ := (N - 1).descFactorial f * ∑ j ∈ range g, (f + j).choose j * (N / 2) ^ j

/-- **Lemma 1(1).** The weights kill all powers under `f`, and give `D_A h_(m - f)(A)` on the others. -/
def Divided : Prop := ∀ (A : Finset ℤ) (f m : ℕ), #A = f + 1 →
  ∑ x ∈ A, weight A x * x ^ m = if m < f then 0 else clear A * hom A (m - f)
/-- **Lemma 1(2).** For parties sorted by node, `Θ` is invertible modulo each prime from `N` on. -/
def Invertible : Prop := ∀ (N f g p : ℕ) (a : Fin (f + g) → Fin N), StrictMono a → p.Prime → N ≤ p →
  IsUnit ((theta a).map (Int.cast : ℤ → ZMod p)).det
/-- **Lemma 1(3).** In each field in which the nodes differ, the monomial less its interpolant on `f` parties has the
value `shift` at each other node. The sizes of these integers for `j < g` sum to at most `Γ`. -/
def Shifts : Prop := ∀ (N f : ℕ) (D : Finset (Fin N)) (i : Fin N), #D = f → i ∉ D →
  (∀ (K : Type) [Field K], Function.Injective (fun k => (node N k : K)) → ∀ j,
    (node N i : K) ^ (f + j) -
      (Lagrange.interpolate D (fun k => (node N k : K)) fun k => (node N k : K) ^ (f + j)).eval (node N i : K) = shift D i j) ∧
  ∀ g, ∑ j ∈ range g, (shift D i j).natAbs ≤ spread N f g
/-- **The figures.** The bound `W = 2^f` holds if all parties answer. For any 17 of 25 at `f = 8`, the least `W` is 10,874,292, which
is `2^23.4` to one place, and `Γ ≤ 2^77.2`. -/
def Figures : Prop := (∀ f g, Widest (f + g) f g (2 ^ f)) ∧ (∀ W, Widest 25 8 9 W ↔ 10874292 ≤ W) ∧
  (2 ^ 467 ≤ 10874292 ^ 20 ∧ 10874292 ^ 20 < 2 ^ 469) ∧ spread 25 8 9 ^ 5 ≤ 2 ^ 386

end LowerBounds.Generic.Dispersed
