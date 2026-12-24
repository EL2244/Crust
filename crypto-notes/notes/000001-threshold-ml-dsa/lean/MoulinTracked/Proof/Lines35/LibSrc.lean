import MoulinTracked.Proof.Signs.PSrc
open MoulinTracked.Proof.Signs Moulin.Proof.Renyi

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped BigOperators Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.XiP

structure PLines (ι Pt : Type) (XS : ℕ) where
  pt : ι → Fin XS → Pt
  low : ℕ
  w : ι → Fin XS → ℤ
  h : ℝ
  σt : ℝ

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

noncomputable def PLines.t (G : PLines ι Pt XS) (A : ι → Fin XS → Bool) (ξ : Sec ι Pt) (a : ι) : ℝ :=
  ((40 * sgn ξ.2.1 a + ∑ x : Fin XS, if x.val < G.low then sgn (A a) x * sgn ξ.1 (G.pt a x) else 0) /
      G.h) *
    (21 * sgn ξ.2.2.1 a +
      ∑ x : Fin XS, if x.val < G.low then 0 else (G.w a x : ℝ) * sgn (A a) x * sgn ξ.1 (G.pt a x))

noncomputable def PLines.src (G : PLines ι Pt XS) (U : Matrix ι ι ℝ) (ρ : ℝ) (A : ι → Fin XS → Bool) :
    Src (Sec ι Pt) ι where
  w _ := 1 / (Fintype.card (Sec ι Pt) : ℝ)
  x ξ := ρ • Moulin.Proof.Renyi.flip ξ.2.2.2 (U *ᵥ fun a => G.t A ξ a / G.σt)
  w_nonneg _ := by positivity
  sum_w := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    have : (Fintype.card (Sec ι Pt) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

noncomputable def PLines.psrc (G : PLines ι Pt XS) (U : Matrix ι ι ℝ) (ρ : ℝ) :
    PSrc (ι → Fin XS → Bool) (Sec ι Pt) ι where
  u _ := 1 / (Fintype.card (ι → Fin XS → Bool) : ℝ)
  u_nonneg _ := by positivity
  sum_u := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    have : (Fintype.card (ι → Fin XS → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  S := G.src U ρ

theorem lines_sym (G : PLines ι Pt XS) (U : Matrix ι ι ℝ) (ρ : ℝ) (A : ι → Fin XS → Bool) :
    Signs.Sym (G.src U ρ A) := by
  intro i
  let f : (ι → Bool) ≃ (ι → Bool) :=
    ⟨fun D => Function.update D i (!D i), fun D => Function.update D i (!D i), fun D => by
      funext j; by_cases h : j = i <;> simp [h, Function.update_of_ne], fun D => by
      funext j; by_cases h : j = i <;> simp [h, Function.update_of_ne]⟩
  refine ⟨Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) f)),
    fun ξ => rfl, fun ξ => ?_⟩
  funext j
  by_cases h : j = i
  · subst h
    simp [PLines.src, Moulin.Proof.Renyi.flip, sgn, f, PLines.t]
    split <;> simp_all
  · simp [PLines.src, Moulin.Proof.Renyi.flip, sgn, f, PLines.t, Function.update_of_ne h]

end MoulinTracked.Proof.Signs35
