import Params
import Problems.Defs
/-! The lattice problems over the integers, to read their definitions against. -/
namespace MlDsa.Lattice
open Params
attribute [local instance] Lean.Grind.Ring.intCast

/-- The bounds: ζ for SelfTargetMSIS, ζstar for MSIS. -/
def ζ : Nat := max (γ₁ - τ * η) (2 * γ₂ + 1 + 2 ^ 12 * τ)
def ζstar : Nat := max (max (2 * (γ₁ - τ * η)) (4 * γ₂ + 2)) (ζ + γ₂)
def Small (b n : Nat) (x : Nat → Int) : Prop := ∀ i < n, (x i).natAbs ≤ b
/-- Coefficient j of a b modulo X^256 + 1. -/
def conv (a b : Nat → Int) (j : Nat) : Int :=
  ((List.range 256).map fun i => if i ≤ j then a i * b (j - i) else -(a i * b (256 + j - i))).sum
/-- Coefficient j of row i of A x, for the first l polynomials of x. -/
def times (A : Problems.Mat) (x : Nat → Int) (i j : Nat) : Int :=
  ((List.range l).map fun m => conv (Sig.Polys.coef (A i m)) (fun n => x (256 * m + n)) j).sum
/-- A s₁ + s₂ modulo q. -/
def sample (A : Problems.Mat) (s : Nat → Int) : List Modular.Fq :=
  (List.range (256 * k)).map fun n => ((times A s (n / 256) (n % 256) + s (256 * l + n) : Int) : Modular.Fq)
end MlDsa.Lattice
