import Sylvanite.Spec.Nizk.Iop
/-!
The parts that both tails share: the degree-enforcing commitment and the projection round.
-/
open Polynomial
namespace Sylvanite.Nizk
variable {F : Type} [Field F] [DecidableEq F]

/-- A leaf: the values of the rows and of the `η` masks at one point. -/
abbrev Leaf (F ι : Type) (η : ℕ) := (ι → F) × (Fin η → F)

/-- Coefficient vectors of `n` polynomials of degree at most `d`. -/
abbrev Polys (F : Type) (n d : ℕ) := Fin n → Fin (d + 1) → F

variable {ι : Type} [Fintype ι] {η d : ℕ}

/-- The leaf at the point `x`. -/
noncomputable def leafAt (P : ι → F[X]) (M : Polys F η d) (x : F) : Leaf F ι η :=
  (fun i => (P i).eval x, fun j => (ofFn (d + 1) (M j)).eval x)

/-- The message `C_j = M_j + ∑ Γ_ji P_i`. -/
noncomputable def degMsg (Γ : Fin η → ι → F) (P : ι → F[X]) (M : Polys F η d) : Polys F η d :=
  fun j => toFn (d + 1) (ofFn (d + 1) (M j) + ∑ i, C (Γ j i) * P i)

/-- The verifier's leaf at `x` from the row values: `M_j(x) = C_j(x) - ∑ Γ_ji f_i`. -/
noncomputable def fillLeaf (Γ : Fin η → ι → F) (Cm : Polys F η d) (x : F) (f : ι → F) :
    Leaf F ι η :=
  (f, fun j => (ofFn (d + 1) (Cm j)).eval x - ∑ i, Γ j i * f i)

/-- The projection round on a committed table `W` of `m` rows and `k` columns (witness, masks and
padding): the challenge fixes the affine map `W ↦ A W + b`, whose value `z` is sent and tested. -/
structure Front (F St X : Type) (m k nz : ℕ) where
  A : St → X → Fin nz → Fin m → Fin k → F
  b : St → X → Fin nz → F
  zok : St → (Fin nz → F) → Bool

/-- The true projection of a table. -/
def Front.proj {St X : Type} {m k nz : ℕ} (fr : Front F St X m k nz) (st : St) (x : X)
    (W : Fin m → Fin k → F) : Fin nz → F :=
  fun r => ∑ i, ∑ c, fr.A st x r i c * W i c + fr.b st x r

end Sylvanite.Nizk
