import Prob.First
import Ring.Bounds
import Fips.Poly
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Problems
open Skel Sig Lean.Grind
open Sig.Polys (Rq coef ofInts matVec)

/-- n independent draws from d. -/
def draws {α : Type} (d : Dist α) (a₀ : α) (n : Nat) : Dist (Nat → α) := prodF (fun _ => d) (fun _ => a₀) (List.range n)
/-- Uniform on 0, …, n − 1. -/
def unifNat (n : Nat) : Dist Nat := Dist.unif (List.range n)

/-- A flat vector as polynomials. -/
def polys (v : Nat → Int) (i : Nat) : NP Int := NP.ofCoeffs fun j => v (256 * i + j)
def polysQ (v : Nat → Int) (i : Nat) : Rq := ofInts fun j => v (256 * i + j)
/-- Ā v = A v_1 + v_2, row i. -/
def abar (A : Nat → Nat → Rq) (v : Nat → Rq) (i : Nat) : Rq := matVec A v i + v (7 + i)

abbrev Mat := Nat → Nat → Rq
/-- The matrix with the 56 · 256 coefficients v, entry (r, l) from place 256 (7 r + l) on. -/
def matOf (v : Nat → Nat) : Mat := fun r l => ofInts fun j => v (256 * (7 * r + l) + j)
def matLaw : Dist Mat := (draws (unifNat 𝐪ₙ) 0 (56 * 256)).map matOf

end Problems
