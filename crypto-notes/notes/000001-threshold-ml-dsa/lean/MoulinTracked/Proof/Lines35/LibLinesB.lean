import MoulinTracked.Proof.Lines35.LibLinesA
open MoulinTracked.Proof.Signs Moulin.Proof.Renyi

open MeasureTheory Matrix Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

noncomputable def PLines.srcInd (G : PLines ι Pt XS) (U : Matrix ι ι ℝ) (ρ : ℝ) :
    Src ((ι → LCoin XS) × (ι → Bool)) ι where
  w _ := 1 / (Fintype.card ((ι → LCoin XS) × (ι → Bool)) : ℝ)
  x ζ := ρ • Moulin.Proof.Renyi.flip ζ.2 (U *ᵥ fun a => G.tl a (ζ.1 a) / G.σt)
  w_nonneg _ := by positivity
  sum_w := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    have : (Fintype.card ((ι → LCoin XS) × (ι → Bool)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

lemma card_mix (ι Pt : Type) [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] (XS : ℕ) :
    (Fintype.card (ι → Fin XS → Bool) : ℝ) * Fintype.card (Sec ι Pt) =
      Fintype.card (Pt → Bool) * Fintype.card ((ι → LCoin XS) × (ι → Bool)) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  have h4 : (4 : ℝ) ^ Fintype.card ι = 2 ^ Fintype.card ι * 2 ^ Fintype.card ι := by
    rw [← mul_pow]; norm_num
  rw [mul_pow, h4]
  ring

theorem mix_Ex (G : PLines ι Pt XS) (U : Matrix ι ι ℝ) (ρ : ℝ) (f : (ι → ℝ) → ℝ) :
    ∑ A, (G.psrc U ρ).u A * ((G.psrc U ρ).S A).Ex f = (G.srcInd U ρ).Ex f := by
  have h := sum_t G (fun t D => f (ρ • Moulin.Proof.Renyi.flip D (U *ᵥ fun a => t a / G.σt)))
  simp only [PLines.psrc, PLines.src, PLines.srcInd, Src.Ex]
  have c1 : (0 : ℝ) < Fintype.card (ι → Fin XS → Bool) := by exact_mod_cast Fintype.card_pos
  have c2 : (0 : ℝ) < Fintype.card (Sec ι Pt) := by exact_mod_cast Fintype.card_pos
  have c3 : (0 : ℝ) < Fintype.card (Pt → Bool) := by exact_mod_cast Fintype.card_pos
  have c4 : (0 : ℝ) < Fintype.card ((ι → LCoin XS) × (ι → Bool)) := by exact_mod_cast Fintype.card_pos
  have cm := card_mix ι Pt XS
  calc ∑ A, 1 / (Fintype.card (ι → Fin XS → Bool) : ℝ) *
        ∑ ξ : Sec ι Pt, 1 / (Fintype.card (Sec ι Pt) : ℝ) *
          f (ρ • Moulin.Proof.Renyi.flip ξ.2.2.2 (U *ᵥ fun a => G.t A ξ a / G.σt))
      = 1 / ((Fintype.card (ι → Fin XS → Bool) : ℝ) * Fintype.card (Sec ι Pt)) *
          ∑ A, ∑ ξ : Sec ι Pt, f (ρ • Moulin.Proof.Renyi.flip ξ.2.2.2 (U *ᵥ fun a => G.t A ξ a / G.σt)) := by
        rw [mul_sum]
        refine sum_congr rfl fun A _ => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun ξ _ => ?_
        field_simp
    _ = 1 / ((Fintype.card (ι → Fin XS → Bool) : ℝ) * Fintype.card (Sec ι Pt)) *
          ((Fintype.card (Pt → Bool) : ℝ) * ∑ ω : ι → LCoin XS, ∑ D : ι → Bool,
            f (ρ • Moulin.Proof.Renyi.flip D (U *ᵥ fun a => G.tl a (ω a) / G.σt))) := by rw [h]
    _ = ∑ ζ : (ι → LCoin XS) × (ι → Bool), 1 / (Fintype.card ((ι → LCoin XS) × (ι → Bool)) : ℝ) *
          f (ρ • Moulin.Proof.Renyi.flip ζ.2 (U *ᵥ fun a => G.tl a (ζ.1 a) / G.σt)) := by
        rw [cm, Fintype.sum_prod_type]
        have hS : (Fintype.card (Pt → Bool) : ℝ) ≠ 0 := c3.ne'
        rw [show ∀ X : ℝ, 1 / ((Fintype.card (Pt → Bool) : ℝ) *
            Fintype.card ((ι → LCoin XS) × (ι → Bool))) * ((Fintype.card (Pt → Bool) : ℝ) * X) =
            1 / (Fintype.card ((ι → LCoin XS) × (ι → Bool)) : ℝ) * X from fun X => by field_simp]
        rw [mul_sum]
        refine sum_congr rfl fun ω _ => ?_
        rw [mul_sum]

theorem mix_F (G : PLines ι Pt XS) (U : Matrix ι ι ℝ) (ρ : ℝ) (u : ι → ℝ) :
    ∑ A, (G.psrc U ρ).u A * ((G.psrc U ρ).S A).F ρ u = (G.srcInd U ρ).F ρ u := by
  simp only [Src.F]
  rw [← mix_Ex, sum_div]
  exact sum_congr rfl fun A _ => by ring

end MoulinTracked.Proof.Signs35
