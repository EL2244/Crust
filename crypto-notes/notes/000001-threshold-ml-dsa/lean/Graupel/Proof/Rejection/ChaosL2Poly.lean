import Graupel.Proof.Rejection.ChaosL2Base
open Graupel.Rejection.Abstract

open MeasureTheory Matrix Finset MvPolynomial

namespace Mldsa.LawG.L2P

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option linter.unusedSectionVars false

theorem piP_form (A : Alg ι) (U : Matrix ι ι ℝ) (p : MP ι) :
    fis (piP (lin Uᵀ p)) (piP (lin Uᵀ p)) =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ ε, fis p (lin (Uᵀ * dg ε * U) p) := by
  rw [A.piP_sq]
  simp only [piP]
  rw [smul_right A, sum_right A]
  congr 1
  refine sum_congr rfl fun ε _ => ?_
  rw [A.lin_lin, A.lin_adj, transpose_transpose, A.lin_lin]

theorem pad (A : Alg ι) (S : Finset ι) (p : MP ι) (hS : On S p) (M : Matrix ι ι ℝ) :
    fis p (lin M p) = fis p (lin (prj S * M * prj S) p) := by
  have hP : lin (prj S) p = p := A.lin_proj S p hS
  have hT : (prj S)ᵀ = prj S := by unfold prj; exact diagonal_transpose _
  calc fis p (lin M p) = fis (lin (prj S) p) (lin M (lin (prj S) p)) := by rw [hP]
    _ = fis p (lin (prj S * M * prj S) p) := by
        rw [A.lin_lin, A.lin_adj, A.lin_lin, hT]

theorem step (A : Alg ι) (U : Matrix ι ι ℝ) (S : Finset ι) (K : ℕ) (p : MP ι)
    (hp : p.IsHomogeneous K) (ε : ι → Bool) :
    fis p (lin (prj S * (Uᵀ * dg ε * U) * prj S) p) ≤ opn (WS U S ε) ^ K * fis p p := by
  have hs : 0 ≤ opn (WS U S ε) := norm_nonneg _
  have hlin := A.lin_le (prj S * (Uᵀ * dg ε * U) * prj S) (opn (WS U S ε)) K p hs
    (fun v => sqn_PMP U S ε v) hp
  have hpp := A.nonneg p
  have hb : 0 ≤ opn (WS U S ε) ^ K * fis p p := mul_nonneg (pow_nonneg hs K) hpp
  have hsq : fis p (lin (prj S * (Uᵀ * dg ε * U) * prj S) p) ^ 2 ≤
      (opn (WS U S ε) ^ K * fis p p) ^ 2 := by
    calc fis p (lin (prj S * (Uᵀ * dg ε * U) * prj S) p) ^ 2
        ≤ fis p p * fis (lin (prj S * (Uᵀ * dg ε * U) * prj S) p)
            (lin (prj S * (Uᵀ * dg ε * U) * prj S) p) := A.cs _ _
      _ ≤ fis p p * (opn (WS U S ε) ^ (2 * K) * fis p p) := mul_le_mul_of_nonneg_left hlin hpp
      _ = (opn (WS U S ε) ^ K * fis p p) ^ 2 := by ring
  nlinarith [hsq, hb]

theorem poly (A : Alg ι) (U : Matrix ι ι ℝ) (S : Finset ι) (K : ℕ) (p : MP ι) (_hU : Uᵀ * U = 1)
    (hS : On S p) (hp : p.IsHomogeneous K) :
    fis (piP (lin Uᵀ p)) (piP (lin Uᵀ p)) ≤ fis p p * betaS U S K := by
  rw [piP_form A U p]
  unfold betaS Graupel.Rejection.Abstract.average
  calc ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ ε, fis p (lin (Uᵀ * dg ε * U) p)
      ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ ε, opn (WS U S ε) ^ K * fis p p := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun ε _ => ?_) (by positivity)
        rw [pad A S p hS]
        exact step A U S K p hp ε
    _ = fis p p * ((∑ η, opn (WS U S η) ^ K) / 2 ^ Fintype.card ι) := by
        rw [← sum_mul]; ring

theorem one (A : Alg ι) (W : WickS ι) (U : Matrix ι ι ℝ) (S : Finset ι) (K : ℕ)
    (a : (ι → ℕ) → ℝ) (hU : Uᵀ * U = 1) :
    ∫ y, Pi (rot U (chaos S K a)) y ^ 2 ∂(gaussian ι) ≤ nsq S K a * betaS U S K := by
  rw [← W.cp S K a, W.pi_rot U _ hU]
  have h := poly A U S K (cp S K a) hU (A.cp_on S K a) (A.cp_hom S K a)
  have hself : fis (cp S K a) (cp S K a) = nsq S K a := by
    rw [A.fis_cp, inter_self]; unfold nsq; exact sum_congr rfl fun m _ => by ring
  rw [← hself]
  simp_rw [sq]
  rw [W.inner]
  exact h

end Mldsa.LawG.L2P
