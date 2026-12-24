import OnLists.Dsa
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
/-! Equidistribution of A y in boxes, and the rounding of FIPS 204: definitions. -/
open Finset Real
-- Here and in all importers: where Classical is open, tests on finite types are classical, as in the modules without Mathlib.
attribute [instance 50] Fintype.decidablePiFintype Fintype.decidableForallFintype Fintype.decidableExistsFintype
namespace Rejected
noncomputable section
open Classical

/-! ## 1. Equidistribution in boxes, for any modulus -/
section
variable {q : ℕ} [NeZero q] {I J : Type} [Fintype I] [Fintype J]

/-- w_a(x) = min(1, 1/(a sin(π|x|/q))) for centred x, and w_a(0) = 1. -/
def w (a : ℝ) (x : ZMod q) : ℝ :=
  if x = 0 then 1 else min 1 (1 / (a * sin (π * (|x.valMinAbs| : ℤ) / q)))

def W (a : ℝ) (u : I → ZMod q) : ℝ := ∏ i, w a (u i)

/-- The product of a matrix and a vector. -/
def app (A : J → I → ZMod q) (y : I → ZMod q) : J → ZMod q := fun j => ∑ i, A j i * y i

/-- Δ_{a,b}(A): the sum over κ ≠ 0 of W_a(κ) W_b(Aᵀκ). -/
def Delta (a b : ℝ) (A : J → I → ZMod q) : ℝ :=
  ∑ κ ∈ univ.erase (0 : J → ZMod q), W a κ * W b (app (fun i j => A j i) κ)

/-- Total variation on the cycle Z_q. -/
def tv (g : ZMod q → ℂ) : ℝ := ∑ x, ‖g (x + 1) - g x‖
end

/-- The mean of f on a finite set. -/
def mean {α : Type} (s : Finset α) (f : α → ℂ) : ℂ := (∑ x ∈ s, f x) / s.card

/-- The same for real values. -/
def avg {α : Type} (s : Finset α) (f : α → ℝ) : ℝ := (∑ x ∈ s, f x) / s.card

/-- The fraction of a finite set on which p holds. -/
def prob {α : Type} (s : Finset α) (p : α → Prop) : ℝ := ((s.filter p).card : ℝ) / s.card

/-- Lemma 1. y is uniform on a product of nonempty sets S i, U is uniform.
The families φ i and g j are indexed by finite types B and C. -/
def FourierBound : Prop :=
  ∀ (q : ℕ) [NeZero q] (I J B C : Type) [Fintype I] [Fintype J] [Fintype B] [Fintype C]
    (a b : ℝ), 0 < a → 0 < b →
  ∀ (S : I → Finset (ZMod q)) (φ : I → B → ZMod q → ℂ), (∀ i, (S i).Nonempty) →
    (∀ i β x, x ∉ S i → φ i β x = 0) → (∀ i x, ∑ β, ‖φ i β x‖ ≤ 1) →
    (∀ i, ∑ β, tv (φ i β) ≤ 2 * (S i).card / b) →
  ∀ (g : J → C → ZMod q → ℂ) (m : J → ℝ),
    (∀ j, ∑ γ, ∑ x, ‖g j γ x‖ ≤ m j) → (∀ j, ∑ γ, tv (g j γ) ≤ 2 * m j / a) →
  ∀ (A : J → I → ZMod q) (v : J → ZMod q),
    ∑ β : I → B, ∑ γ : J → C,
      ‖mean (Fintype.piFinset S) (fun y => (∏ i, φ i (β i) (y i)) * ∏ j, g j (γ j) (app A y j - v j))
        - mean (Fintype.piFinset S) (fun y => ∏ i, φ i (β i) (y i))
          * mean univ (fun U : J → ZMod q => ∏ j, g j (γ j) (U j))‖
      ≤ Delta a b A * ∏ j, (m j / q)

/-! ## 2. FIPS 204 -/

def q : ℕ := 8380417
instance : Fact q.Prime := ⟨by norm_num [q]⟩
abbrev Zq := ZMod q
abbrev Poly := Fin 256 → Zq
/-- Coefficient i of polynomial r of a vector of k polynomials. -/
abbrev Idx (k : ℕ) := Fin k × Fin 256
abbrev Vec (k : ℕ) := Idx k → Zq
abbrev Mat (k l : ℕ) := Fin k → Fin l → Poly

/-- The matrix of multiplication by a in Z_q[X]/(X^256 + 1); i - j is taken modulo 256. -/
def nega (a : Poly) (i j : Fin 256) : Zq := if j ≤ i then a (i - j) else - a (i - j)
/-- A matrix of polynomials, read by coefficients. Its transpose is A*. -/
def flat {k l : ℕ} (A : Mat k l) : Idx k → Idx l → Zq := fun ri cj => nega (A ri.1 cj.1) ri.2 cj.2
/-- |x mod± q|. -/
def size (x : Zq) : ℤ := |x.valMinAbs|

/-- Algorithms 37 and 38. -/
def highBits (γ2 : ℕ) (r : Zq) : Zq := (OnLists.highBits γ2 r.val : ℤ)
def lowBits (γ2 : ℕ) (r : Zq) : ℤ := OnLists.lowBits γ2 r.val

end
end Rejected
