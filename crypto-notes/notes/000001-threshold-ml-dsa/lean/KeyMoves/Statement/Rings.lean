import Common.Oracle

/-! # Moves of a key on rows: rings, points and checks

The model follows proofs/key-moves-by-rows.md. All forms of the key are read at once. `A` is the product of their rings of points, `V` holds the key vector,
and `B` is the product of the check rings, which holds coins, blinding values and blinds. Forms modulo powers of 2 that share a check ring share one
factor of `A`. For large groups all points are read less the slot `a₁`, which then stands at 0. A *cell* is a vector with its blinding values.
A polynomial is the list of its coefficients, so a list of length `f + 1` has degree at most `f`. -/
namespace KeyMoves
open Finset

/-- The types of the model: points, vectors, check rings, strings that other steps read from streams, profiles and names (answers of the hashes). -/
structure Sorts where
  (A V B S Prof Name : Type)
  [ringA : CommRing A] [groupV : AddCommGroup V] [moduleV : Module A V] [ringB : CommRing B] [algebraB : Algebra A B] [groupS : AddCommGroup S]
  [finV : Fintype V] [finB : Fintype B] [finS : Fintype S]
  [eqV : DecidableEq V] [eqB : DecidableEq B] [eqProf : DecidableEq Prof] [eqName : DecidableEq Name]
attribute [instance] Sorts.ringA Sorts.groupV Sorts.moduleV Sorts.ringB Sorts.algebraB Sorts.groupS Sorts.finV Sorts.finB Sorts.finS
  Sorts.eqV Sorts.eqB Sorts.eqProf Sorts.eqName

variable (T : Sorts)
abbrev Cell := T.V × T.B
/-- An entry of a table. A step reads the part that it needs. -/
abbrev Val := Cell T × T.S

/-- What a profile fixes of the algebra. -/
structure Rings where
  /-- Line `j` has the point `pt j`, for `j` from 1 to `room`, and `pt 0` is 0. -/
  pt : ℕ → T.A
  room : ℕ
  inv : T.A → T.A
  /-- The sum `∑ γ^l V_l` of `Comb`, in each check ring with its own coin. -/
  comb : T.B → T.V →ₗ[T.A] T.B
  /-- The weighted sum of the rows in Verdict, under weights that are read from a string. -/
  weigh : T.S → T.V →ₗ[T.A] T.B
  /-- A dealing has `w` outputs, and these maps lay them into one cell and one coin. Coordinates of a dealt value that no output reads are sent too. -/
  joinCell : (w : ℕ) → (Fin w → Cell T) →ₗ[T.A] Cell T
  joinCoin : (w : ℕ) → (Fin w → T.B) →ₗ[T.A] T.B
  /-- The long opening cuts a vector into `w` parts, the coefficients of its polynomials, and `glue` reads it back. -/
  cut : (w : ℕ) → T.V →ₗ[T.A] Fin w → T.V
  glue : (w : ℕ) → (Fin w → T.V) →ₗ[T.A] T.V

variable {T} {M : Type} [AddCommGroup M] [Module T.A M]
/-- The value of a polynomial. -/
def poly (c : List M) (x : T.A) : M := c.foldr (fun a r => a + x • r) 0
/-- The fraction of the values in `X` that meet `p`. -/
noncomputable def share (X : Type) [Fintype X] (p : X → Prop) : ℝ := (Nat.card {x // p x} : ℝ) / Fintype.card X

namespace Rings
variable (R : Rings T)
/-- The Lagrange weight of `i` in `Q` at `x`. -/
def weight (Q : Finset ℕ) (i : ℕ) (x : T.A) : T.A := ∏ l ∈ Q.erase i, (x - R.pt l) * R.inv (R.pt i - R.pt l)
/-- The value at `x` of the polynomial through the values `y` at the points of `Q`. -/
def through (Q : Finset ℕ) (y : ℕ → M) (x : T.A) : M := ∑ i ∈ Q, R.weight Q i x • y i
/-- `φ_U` at the point of line `j`: it has degree `#U`, the value 1 at 0 and zeros on `U`. -/
def off (U : Finset ℕ) (j : ℕ) : T.A := ∏ u ∈ U, (R.pt j - R.pt u) * R.inv (0 - R.pt u)
/-- `Comb` of a cell under the coin `γ`. -/
def Comb (γ : T.B) (c : Cell T) : T.B := c.2 + R.comb γ c.1
/-- The outputs of a dealing by the dealers `S`, where `x i` came from dealer `i`: output `h` is `∑ p_i^h x_i`. -/
def outputs (S : Finset ℕ) (w : ℕ) (x : ℕ → M) (h : Fin w) : M := ∑ i ∈ S, R.pt i ^ (h : ℕ) • x i
/-- The value at the point of line `j` of the polynomials of the long opening, for `w` parts. -/
def spread (w : ℕ) (v : T.V) (j : ℕ) : T.V := ∑ h : Fin w, R.pt j ^ (h : ℕ) • R.cut w v h

/-- The premises on the algebra. `e₁` is the error of `Comb`, `e₂` that of the weights and `e₃` that of a blind. -/
structure Ok (e₁ e₂ e₃ : ℝ) : Prop where
  errors : 0 ≤ e₁ ∧ 0 ≤ e₂ ∧ 0 ≤ e₃
  zero : R.pt 0 = 0
  units : ∀ i ≤ R.room, ∀ j ≤ R.room, i ≠ j → R.inv (R.pt i - R.pt j) * (R.pt i - R.pt j) = 1
  cells : ∀ w, 0 < w → Function.Surjective (R.joinCell w)
  coins : ∀ w, 0 < w → Function.Surjective (R.joinCoin w)
  parts : ∀ w, 0 < w → ∀ v, R.glue w (R.cut w v) = v
  comb : ∀ v ≠ 0, ∀ b, share T.B (fun γ => R.comb γ v = b) ≤ e₁
  weigh : ∀ v ≠ 0, share T.S (fun α => R.weigh α v = 0) ≤ e₂
  blind : ∀ z : T.B, z ≠ 0 → ∀ y, share T.B (fun b => b * z = y) ≤ e₃
end Rings

end KeyMoves
