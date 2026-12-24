import Graupel.Proof.GLawGSrcS1
import Graupel.Proof.Rejection.ChaosL2Poly
import Graupel.Proof.Rejection.ChaosWick2
open Graupel.Rejection.Abstract

open MeasureTheory Matrix Finset MvPolynomial

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def piPW (ψ : (ι → Bool) → ℝ) (p : MP ι) : MP ι :=
  ((2 : ℝ) ^ Fintype.card ι)⁻¹ • ∑ ε, ψ ε • lin (dg ε) p

noncomputable def FrKW (ψ : (ι → Bool) → ℝ) (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (r K : ℕ) :
    (ι → ℝ) → ℝ :=
  PiW ψ (rot U fun x => ∑ S ∈ powersetCard r (univ : Finset ι), chaos S K (dS d S) x)

noncomputable def GKW (ψ : (ι → Bool) → ℝ) (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (K : ℕ) (y : ι → ℝ) : ℝ :=
  ∑ r ∈ Icc 1 (Fintype.card ι), FrKW ψ d U r K y

namespace SrcW

open Mldsa.LawG.L2P

def eqv (θ θ' : ι → Bool) : ι → Bool := fun a => θ a == θ' a

lemma eqv_invol (θ : ι → Bool) : Function.Involutive (eqv θ) := fun η => by
  funext a; simp only [eqv]; cases θ a <;> cases η a <;> rfl

lemma dg_mul (θ θ' : ι → Bool) : dg θ' * dg θ = dg (eqv θ θ') := by
  unfold dg
  rw [diagonal_mul_diagonal]
  congr 1; funext a
  unfold sign eqv
  cases θ a <;> cases θ' a <;> simp

lemma dg_T (θ : ι → Bool) : (dg θ)ᵀ = dg θ := by unfold dg; exact diagonal_transpose _

lemma sqn_dg (θ : ι → Bool) (v : ι → ℝ) : sqn (dg θ *ᵥ v) = sqn v := by
  unfold sqn dg
  refine sum_congr rfl fun a _ => ?_
  rw [mulVec_diagonal, mul_pow]
  unfold sign; split <;> norm_num

theorem wick_piW (hA : Alg ι) (hW : WickS ι) (ψ : (ι → Bool) → ℝ) (U : Matrix ι ι ℝ) (p : MP ι)
    (hU : Uᵀ * U = 1) : PiW ψ (rot U (wick p)) = wick (piPW ψ (lin Uᵀ p)) := by
  funext y
  unfold PiW rot Graupel.Rejection.Abstract.average piPW
  rw [hW.smul, hW.sum, div_eq_inv_mul]
  congr 1
  refine sum_congr rfl fun ε _ => ?_
  dsimp only
  rw [hW.smul, hA.lin_lin, hW.lin _ _ _ (Wick.orth_UtD U hU ε), ← mulVec_mulVec,
    Wick.flip_eq_mulVec]

theorem fisW_le (hA : Alg ι) (ψ : (ι → Bool) → ℝ) (q : MP ι) (B : (ι → Bool) → ℝ)
    (hB : ∀ θ, |fis q (lin (dg θ) q)| ≤ B θ) :
    fis (piPW ψ q) (piPW ψ q) ≤ Graupel.Rejection.Abstract.average (fun ε => ψ ε ^ 2) * Graupel.Rejection.Abstract.average B := by
  set c : ℝ := ((2 : ℝ) ^ Fintype.card ι)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hB0 : ∀ θ, 0 ≤ B θ := fun θ => (abs_nonneg _).trans (hB θ)
  have e1 : fis (piPW ψ q) (piPW ψ q) =
      c * c * ∑ ε, ∑ ε', ψ ε * ψ ε' * fis q (lin (dg (eqv ε ε')) q) := by
    unfold piPW
    simp only [hA.smul_left, smul_right hA, hA.sum_left, sum_right hA]
    rw [← hc, ← mul_assoc]
    congr 1
    refine sum_congr rfl fun ε _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun ε' _ => ?_
    rw [hA.lin_adj, hA.lin_lin, dg_T, dg_mul]
    ring
  have e2 : ∀ ε, ∑ ε', |ψ ε| * |ψ ε'| * B (eqv ε ε') = ∑ η, |ψ ε| * |ψ (eqv ε η)| * B η := by
    intro ε
    let e : (ι → Bool) ≃ (ι → Bool) := (eqv_invol ε).toPerm
    rw [← e.sum_comp]
    refine sum_congr rfl fun η _ => ?_
    have : eqv ε (e η) = η := eqv_invol ε η
    simp only [e, Function.Involutive.coe_toPerm] at this ⊢
    rw [this]
  have cs : ∀ η, ∑ ε, |ψ ε| * |ψ (eqv ε η)| ≤ ∑ ε, ψ ε ^ 2 := by
    intro η
    have h2 : ∑ ε, ψ (eqv ε η) ^ 2 = ∑ ε, ψ ε ^ 2 := by
      let e' : (ι → Bool) ≃ (ι → Bool) :=
        ⟨fun ε => eqv ε η, fun ε => eqv ε η, fun ε => by
          funext a; simp only [eqv]; cases ε a <;> cases η a <;> rfl, fun ε => by
          funext a; simp only [eqv]; cases ε a <;> cases η a <;> rfl⟩
      exact e'.sum_comp (fun ε => ψ ε ^ 2)
    have s1 : (∑ ε, |ψ ε| * |ψ (eqv ε η)|) ^ 2 ≤ (∑ ε, ψ ε ^ 2) * ∑ ε, ψ (eqv ε η) ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun ε => |ψ ε|) (fun ε => |ψ (eqv ε η)|)
      simpa [sq_abs] using this
    rw [h2] at s1
    have s0 : 0 ≤ ∑ ε, ψ ε ^ 2 := sum_nonneg fun ε _ => sq_nonneg _
    nlinarith [sum_nonneg fun ε (_ : ε ∈ univ) => mul_nonneg (abs_nonneg (ψ ε)) (abs_nonneg (ψ (eqv ε η)))]
  rw [e1]
  calc c * c * ∑ ε, ∑ ε', ψ ε * ψ ε' * fis q (lin (dg (eqv ε ε')) q)
      ≤ c * c * ∑ ε, ∑ ε', |ψ ε| * |ψ ε'| * B (eqv ε ε') := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun ε _ => sum_le_sum fun ε' _ => ?_)
          (by positivity)
        calc ψ ε * ψ ε' * fis q (lin (dg (eqv ε ε')) q)
            ≤ |ψ ε * ψ ε' * fis q (lin (dg (eqv ε ε')) q)| := le_abs_self _
          _ = |ψ ε| * |ψ ε'| * |fis q (lin (dg (eqv ε ε')) q)| := by rw [abs_mul, abs_mul]
          _ ≤ |ψ ε| * |ψ ε'| * B (eqv ε ε') :=
              mul_le_mul_of_nonneg_left (hB _) (by positivity)
    _ = c * c * ∑ η, B η * ∑ ε, |ψ ε| * |ψ (eqv ε η)| := by
        rw [sum_congr rfl fun ε _ => e2 ε, sum_comm]
        congr 1
        refine sum_congr rfl fun η _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun ε _ => by ring
    _ ≤ c * c * ∑ η, B η * ∑ ε, ψ ε ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun η _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (cs η) (hB0 η)
    _ = Graupel.Rejection.Abstract.average (fun ε => ψ ε ^ 2) * Graupel.Rejection.Abstract.average B := by
        unfold Graupel.Rejection.Abstract.average; rw [← sum_mul, hc]; field_simp

theorem step_abs (A : Alg ι) (U : Matrix ι ι ℝ) (S : Finset ι) (K : ℕ) (p : MP ι)
    (hp : p.IsHomogeneous K) (ε : ι → Bool) :
    |fis p (lin (prj S * (Uᵀ * dg ε * U) * prj S) p)| ≤ opn (WS U S ε) ^ K * fis p p := by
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
  exact abs_le.2 ⟨by nlinarith [hsq, hb], by nlinarith [hsq, hb]⟩

lemma form (A : Alg ι) (U : Matrix ι ι ℝ) (p : MP ι) (θ : ι → Bool) :
    fis (lin Uᵀ p) (lin (dg θ) (lin Uᵀ p)) = fis p (lin (Uᵀ * dg θ * U) p) := by
  rw [A.lin_adj, transpose_transpose, A.lin_lin, A.lin_lin, Matrix.mul_assoc]

theorem polyW (A : Alg ι) (ψ : (ι → Bool) → ℝ) (U : Matrix ι ι ℝ) (S : Finset ι) (K : ℕ) (p : MP ι)
    (hS : On S p) (hp : p.IsHomogeneous K) :
    fis (piPW ψ (lin Uᵀ p)) (piPW ψ (lin Uᵀ p)) ≤
      Graupel.Rejection.Abstract.average (fun ε => ψ ε ^ 2) * (fis p p * betaS U S K) := by
  have h := fisW_le A ψ (lin Uᵀ p) (fun θ => opn (WS U S θ) ^ K * fis p p) fun θ => by
    rw [form A U p θ, pad A S p hS]; exact step_abs A U S K p hp θ
  refine h.trans (le_of_eq ?_)
  congr 1
  unfold betaS Graupel.Rejection.Abstract.average
  rw [← sum_mul]; ring

theorem contractW (A : Alg ι) (ψ : (ι → Bool) → ℝ) (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1) (K : ℕ)
    (Y : MP ι) (hY : Y.IsHomogeneous K) :
    fis (piPW ψ (lin Uᵀ Y)) (piPW ψ (lin Uᵀ Y)) ≤ Graupel.Rejection.Abstract.average (fun ε => ψ ε ^ 2) * fis Y Y := by
  have hq := A.lin_hom Uᵀ K Y hY
  have hqq : fis (lin Uᵀ Y) (lin Uᵀ Y) ≤ fis Y Y := by
    have h := A.lin_le Uᵀ 1 K Y zero_le_one (fun v => by rw [sqn_orth U hU v]; simp) hY
    simpa using h
  have h := fisW_le A ψ (lin Uᵀ Y) (fun _ => fis Y Y) fun θ => by
    refine (abs_fis_le A _ _).trans ?_
    have h1 := A.lin_le (dg θ) 1 K (lin Uᵀ Y) zero_le_one (fun v => by rw [sqn_dg]; simp) hq
    have h1' : fis (lin (dg θ) (lin Uᵀ Y)) (lin (dg θ) (lin Uᵀ Y)) ≤ fis (lin Uᵀ Y) (lin Uᵀ Y) := by
      simpa using h1
    have h0 := A.nonneg (lin Uᵀ Y)
    calc √(fis (lin Uᵀ Y) (lin Uᵀ Y)) * √(fis (lin (dg θ) (lin Uᵀ Y)) (lin (dg θ) (lin Uᵀ Y)))
        ≤ √(fis (lin Uᵀ Y) (lin Uᵀ Y)) * √(fis (lin Uᵀ Y) (lin Uᵀ Y)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1') (Real.sqrt_nonneg _)
      _ = fis (lin Uᵀ Y) (lin Uᵀ Y) := Real.mul_self_sqrt h0
      _ ≤ fis Y Y := hqq
  refine h.trans (le_of_eq ?_)
  congr 1
  unfold Graupel.Rejection.Abstract.average; simp

end SrcW

end Mldsa.LawG.Ad
