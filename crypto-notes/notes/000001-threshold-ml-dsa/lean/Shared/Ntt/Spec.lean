import Common.MLDSA
import Common.Standard.Transform
/-! # The transform of FIPS 204

NTT(w) lists the values of w at the 256 roots of X^256 + 1, in the order of equation (7.1) of FIPS 204. -/
open Common
noncomputable section
namespace Shared.Games.Rust.Ntt
open Finset Function

/-- BitRev8 (Algorithm 43): the low eight bits of m in the opposite order. -/
def brv (m : ℕ) : ℕ := Standards.Fips204.BitRev8 (.ofNat 256 m)
/-- The root zeta^(2 BitRev8(i) + 1), with zeta = 1753. -/
def root (i : ℕ) : Fq := 1753 ^ (2 * brv i + 1)
/-- NTT (Algorithm 41). -/
def ntt (w : Fin 256 → Fq) : Fin 256 → Fq := Standard.ntt w
/-- Its inverse (Algorithm 42). -/
def intt : (Fin 256 → Fq) → Fin 256 → Fq := Standard.intt
theorem brv_form (m : ℕ) : brv m = ((List.range 8).map fun j => m / 2 ^ j % 2 * 2 ^ (7 - j)).sum :=
  Standard.Transform.bitRev8_eq m
theorem ntt_form (w : Fin 256 → Fq) (i) : ntt w i = ∑ k, w k * root i ^ (k : ℕ) := by
  rw [ntt, Standard.Transform.ntt_eq, root, brv_form]; rfl
theorem intt_form : intt = invFun ntt :=
  Standard.Transform.intt_eq_invFun.trans (congrArg invFun (funext Standard.Transform.ntt_eq).symm)
theorem brv_fun : brv = fun m => ((List.range 8).map fun j => m / 2 ^ j % 2 * 2 ^ (7 - j)).sum := funext brv_form
theorem ntt_fun : ntt = fun (w : Fin 256 → Fq) (i : Fin 256) => ∑ k, w k * root i ^ (k : ℕ) := funext₂ ntt_form
theorem intt_fun : intt = invFun ntt := intt_form
/-- Polynomial j of a vector of polynomials. -/
def elt {n : ℕ} {S : Type} (v : Vec n S) (j : Fin n) : Fin 256 → S := fun k => v (finProdFinEquiv (j, k))

def Carries : Prop := ∀ (n : ℕ) (a : Fin 256 → Fq) (v : Vec n Fq) (j : Fin n),
  ntt (ringMul a v j) = ntt a * ntt (elt v j)
def Applies : Prop := ∀ (A : Mat) (v : Vec 5 Fq) (r : Fin 6),
  intt (∑ j, ntt (A r j) * ntt (elt v j)) = elt (A.app v) r
end Shared.Games.Rust.Ntt
