import Whiteout.Proof.Base.Negacyclic
/-! # Smoothing of the kernel of a random matrix: definitions -/

namespace Whiteout.Smoothing
open Real Finset Matrix
noncomputable def N (v x : ℝ) : ℝ := exp (-x ^ 2 / (2 * v)) / √(2 * π * v)
noncomputable def dualVar (v : ℝ) : ℝ := (Base.Negacyclic.Q : ℝ) ^ 2 / (4 * π ^ 2 * v)

noncomputable def th (u : ℝ) (t : Base.Negacyclic.Fq) : ℝ :=
  ∑' k : ℤ, exp (-((Base.Negacyclic.Q : ℝ) * k + (t.val : ℝ)) ^ 2 / (2 * u))
noncomputable abbrev ψ : AddChar Base.Negacyclic.Fq ℂ := ZMod.stdAddChar
def red {ι : Type*} (x : ι → ℤ) : ι → Base.Negacyclic.Fq := fun i => (x i : Base.Negacyclic.Fq)

noncomputable def cosetSum {κ ι : Type*} [Fintype κ] [Fintype ι] (M : Matrix κ ι Base.Negacyclic.Fq)
    (v μ : ι → ℝ) (w : κ → Base.Negacyclic.Fq) : ℝ :=
  ∑' x : ι → ℤ, if M *ᵥ red x = w then ∏ i, N (v i) ((x i : ℝ) - μ i) else 0

noncomputable def epsM {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] (M : Matrix κ ι Base.Negacyclic.Fq)
    (u : ι → ℝ) : ℝ :=
  ∑ a : κ → Base.Negacyclic.Fq, ∏ i, th (u i) ((Mᵀ *ᵥ a) i) - 1

open Classical in
noncomputable def subSum {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Base.Negacyclic.Fq → ℝ)
    (W : Submodule Base.Negacyclic.Fq (ι → Base.Negacyclic.Fq)) (c : ι → Base.Negacyclic.Fq) : ℝ :=
  ∑ x ∈ univ.filter (fun x : ι → Base.Negacyclic.Fq => x ∈ W), ∏ i, f (x i + c i)

def barA (A : Base.Negacyclic.Mat) :
    Matrix (Fin 6 × Fin 256) ((Fin 5 × Fin 256) ⊕ (Fin 6 × Fin 256)) Base.Negacyclic.Fq :=
  Matrix.fromCols (fun p l => Base.Negacyclic.nega (A p.1 l.1) p.2 l.2) 1
def root (j : Fin 256) : Base.Negacyclic.Fq := (1753 : Base.Negacyclic.Fq) ^ (2 * (j : ℕ) + 1)

def IJ (J : Finset (Fin 256)) : Submodule Base.Negacyclic.Fq Base.Negacyclic.Rq where
  carrier := {x | ∀ j ∈ J, ∑ i : Fin 256, x i * root j ^ (i : ℕ) = 0}
  add_mem' := by
    intro a b ha hb j hj
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha j hj, hb j hj, add_zero]
  zero_mem' := by intro j _; simp
  smul_mem' := by
    intro c x hx j hj
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx j hj, mul_zero]
noncomputable def SJ (f : Base.Negacyclic.Fq → ℝ) (J : Finset (Fin 256)) : ℝ := subSum f (IJ J) 0

def blocks (a b : ℝ) : (Fin 5 × Fin 256) ⊕ (Fin 6 × Fin 256) → ℝ :=
  Sum.elim (fun _ => a) (fun _ => b)

noncomputable def avgBound (f1 f2 : Base.Negacyclic.Fq → ℝ) : ℝ :=
  (f1 0 ^ 1280 * f2 0 ^ 1536 - 1) +
    ∑ J ∈ univ.filter (fun J : Finset (Fin 256) => J ≠ univ),
      (SJ f2 J ^ 6 - 1) * (SJ f1 J / (Base.Negacyclic.Q : ℝ) ^ (256 - #J)) ^ 5

end Whiteout.Smoothing
