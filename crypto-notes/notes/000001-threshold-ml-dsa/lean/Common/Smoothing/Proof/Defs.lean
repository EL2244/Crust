import Common.Smoothing.Proof.Variance
import Common.Smoothing.Proof.Negacyclic
/-! # Sums over cosets of the kernel of a matrix modulo q -/
namespace Common.Smoothing
open Real Finset Matrix

/-- The normal density with variance `v`. -/
noncomputable def N (v x : ℝ) : ℝ := exp (-x ^ 2 / (2 * v)) / √(2 * π * v)

/-- The variance `(q/(2π s))²` of the dual sum, for `v = s²`. -/
noncomputable def dualVar (v : ℝ) : ℝ := (q : ℝ) ^ 2 / (4 * π ^ 2 * v)

/-- The sum of exp(-x²/2u) over the integers x ≡ t mod q. With u = dualVar v this is the sum over k of exp(-2π² v (k
+ t/q)²), one coordinate of the dual-lattice sum. -/
noncomputable def th (u : ℝ) (t : Fq) : ℝ :=
  ∑' k : ℤ, exp (-((q : ℝ) * k + (t.val : ℝ)) ^ 2 / (2 * u))

/-- The standard additive character t ↦ exp(2πi t/q) of ℤ_q. -/
noncomputable abbrev ψ : AddChar Fq ℂ := ZMod.stdAddChar

/-- Reduction mod q of an integer vector. -/
def red {ι : Type*} (x : ι → ℤ) : ι → Fq := fun i => (x i : Fq)

/-- The coset sum: sum of N_Σ(x - μ) over the integer vectors x with M x = w mod q, Σ = diag(v). -/
noncomputable def cosetSum {κ ι : Type*} [Fintype κ] [Fintype ι] (M : Matrix κ ι Fq)
    (v μ : ι → ℝ) (w : κ → Fq) : ℝ :=
  ∑' x : ι → ℤ, if M *ᵥ red x = w then ∏ i, N (v i) ((x i : ℝ) - μ i) else 0

/-- The error term: the sum of `exp(-2π² ∑ v_i ξ_i²)` over the nonzero `ξ = Mᵀ a/q + k`, written with `u_i = dualVar
v_i`. -/
noncomputable def epsM {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] (M : Matrix κ ι Fq)
    (u : ι → ℝ) : ℝ :=
  ∑ a : κ → Fq, ∏ i, th (u i) ((Mᵀ *ᵥ a) i) - 1

open Classical in
/-- The sum over a shifted subspace of a product weight. -/
noncomputable def subSum {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Fq → ℝ)
    (W : Submodule Fq (ι → Fq)) (c : ι → Fq) : ℝ :=
  ∑ x ∈ univ.filter (fun x : ι → Fq => x ∈ W), ∏ i, f (x i + c i)

/-- [A | I] as a matrix over ℤ_q on coefficient vectors. -/
def barA (A : Mat) :
    Matrix (Fin 6 × Fin 256) ((Fin 5 × Fin 256) ⊕ (Fin 6 × Fin 256)) Fq :=
  Matrix.fromCols (fun p l => nega (A p.1 l.1) p.2 l.2) 1

/-- The 256 roots of X^256 + 1 in ℤ_q: ζ^(2j+1) with ζ = 1753 (FIPS 204 section 2.5). -/
def root (j : Fin 256) : Fq := (1753 : Fq) ^ (2 * (j : ℕ) + 1)

/-- The ideal I_J of R_q: elements that vanish in the slots of J. -/
def IJ (J : Finset (Fin 256)) : Submodule Fq Rq where
  carrier := {x | ∀ j ∈ J, ∑ i : Fin 256, x i * root j ^ (i : ℕ) = 0}
  add_mem' := by
    intro a b ha hb j hj
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha j hj, hb j hj, add_zero]
  zero_mem' := by intro j _; simp
  smul_mem' := by
    intro c x hx j hj
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx j hj, mul_zero]

/-- S(J): with f = th u, the sum over the integer lift of I_J of exp(-|x|²/2u). -/
noncomputable def SJ (f : Fq → ℝ) (J : Finset (Fin 256)) : ℝ := subSum f (IJ J) 0

/-- Variances by part: `a` on the 1,280 coordinates of the first part and `b` on the 1,536 of the second. -/
def blocks (a b : ℝ) : (Fin 5 × Fin 256) ⊕ (Fin 6 × Fin 256) → ℝ :=
  Sum.elim (fun _ => a) (fun _ => b)

/-- The bound on the mean of the error term: the dual vector 0, and the others grouped by the ideal that they
generate. -/
noncomputable def avgBound (f1 f2 : Fq → ℝ) : ℝ :=
  (f1 0 ^ 1280 * f2 0 ^ 1536 - 1) +
    ∑ J ∈ univ.filter (fun J : Finset (Fin 256) => J ≠ univ),
      (SJ f2 J ^ 6 - 1) * (SJ f1 J / (q : ℝ) ^ (256 - #J)) ^ 5

end Common.Smoothing
