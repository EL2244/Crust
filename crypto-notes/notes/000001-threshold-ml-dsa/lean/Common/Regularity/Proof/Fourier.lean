import Common.Regularity.Proof.FourierView
import Common.Regularity.Proof.Plan

/-! # The bound summed over pieces

The errors of the counts, summed over all views, are at most the number of nonces times the bound of the envelopes. Both
laws have total mass one, so a test with values in [0, 1] gains at most half of that bound. -/

noncomputable section
namespace Common.Regularity
open Finset
open scoped BigOperators

namespace Chars

variable {F I K κ β γ : Type} [CommRing F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype K]
  [DecidableEq K] [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  {ψ : AddChar F ℂ} {L : (I → F) → K → F} {L' : (K → F) → I → F} {Y : Finset F} {cell : F → κ}
  {f : (K → κ) → I → F → β} {g : (K → κ) → K → F → γ} {psiY psiW : F → ℝ}

theorem views_le (hψ : ψ.IsPrimitive) (adjoint : ∀ v y, ∑ k, v k * L y k = ∑ i, L' v i * y i) (h0 : L' 0 = 0)
    (hY : ∀ a i x, ∑ b, ‖sumAt ψ {s ∈ Y | f a i s = b} x‖ ≤ #Y * psiY x)
    (hW : ∀ a k x, ∑ c, ‖sumAt ψ {s ∈ ({w | cell w = a k} : Finset F) | g a k s = c} x‖ ≤
      #({w | cell w = a k} : Finset F) * psiW x) :
    ∑ x, |(#{y ∈ Fintype.piFinset (pieceY Y f x) | ∀ k, L y k ∈ pieceW cell g x k} : ℝ) - share Y cell f g x| ≤
      #(Fintype.piFinset fun _ : I => Y) * ∑ v ∈ univ.erase 0, (∏ k, psiW (v k)) * ∏ i, psiY (L' v i) := by
  refine (sum_le_sum fun x _ => count_le hψ adjoint h0 _ _).trans ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun v _ => ?_
  refine (sum_views
    (fun a k c => ‖sumAt ψ {s ∈ ({w | cell w = a k} : Finset F) | g a k s = c} (v k)‖ / Fintype.card F)
    fun a i b => ‖sumAt ψ {s ∈ Y | f a i s = b} (L' v i)‖).trans_le ?_
  calc _ ≤ ∑ a : K → κ, (∏ k, (#({w | cell w = a k} : Finset F) * psiW (v k) / Fintype.card F : ℝ)) *
        ∏ i, (#Y * psiY (L' v i) : ℝ) := by
        refine sum_le_sum fun a _ => ?_
        have n1 : ∀ k, 0 ≤ ∑ c, ‖sumAt ψ {s ∈ ({w | cell w = a k} : Finset F) | g a k s = c} (v k)‖ / Fintype.card F :=
          fun k => sum_nonneg fun _ _ => by positivity
        have n2 : ∀ i, 0 ≤ ∑ b, ‖sumAt ψ {s ∈ Y | f a i s = b} (L' v i)‖ := fun i => sum_nonneg fun _ _ => by positivity
        have l1 := prod_le_prod₀ (s := univ) (fun k _ => n1 k) fun k _ =>
          (sum_div _ _ _).ge.trans (div_le_div_of_nonneg_right (hW a k (v k)) (Nat.cast_nonneg _))
        exact mul_le_mul l1 (prod_le_prod₀ (fun i _ => n2 i) fun i _ => hY a i _) (prod_nonneg fun i _ => n2 i)
          ((prod_nonneg fun k _ => n1 k).trans l1)
    _ = _ := by
        rw [← sum_mul, sum_cells, prod_mul_distrib, Fintype.card_piFinset, Nat.cast_prod]
        ring

omit [DecidableEq I] in
/-- A test with values in [0, 1] tells two weights of one total apart by at most half their distance. -/
theorem half_le (D c s : I → ℝ) (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1) (h : ∑ x, c x = ∑ x, s x) :
    |∑ x, D x * c x - ∑ x, D x * s x| ≤ (∑ x, |c x - s x|) / 2 := by
  have e : ∑ x, D x * c x - ∑ x, D x * s x = ∑ x, (D x - 1 / 2) * (c x - s x) := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, h]
    ring
  rw [e, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  have : |D x - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [(hD x).1], by linarith [(hD x).2]⟩
  rw [abs_mul]
  nlinarith [abs_nonneg (c x - s x)]

theorem test_le (hψ : ψ.IsPrimitive) (adjoint : ∀ v y, ∑ k, v k * L y k = ∑ i, L' v i * y i) (h0 : L' 0 = 0)
    (hne : Y.Nonempty) (hY : ∀ a i x, ∑ b, ‖sumAt ψ {s ∈ Y | f a i s = b} x‖ ≤ #Y * psiY x)
    (hW : ∀ a k x, ∑ c, ‖sumAt ψ {s ∈ ({w | cell w = a k} : Finset F) | g a k s = c} x‖ ≤
      #({w | cell w = a k} : Finset F) * psiW x)
    (D : (K → κ) × (I → β) × (K → γ) → ℝ) (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1) :
    |(𝔼 y ∈ Fintype.piFinset fun _ => Y, D (viewOf cell f g y (L y))) -
      𝔼 y ∈ Fintype.piFinset fun _ => Y, 𝔼 w, D (viewOf cell f g y w)| ≤
      (∑ v ∈ univ.erase 0, (∏ k, psiW (v k)) * ∏ i, psiY (L' v i)) / 2 := by
  have hN : (0 : ℝ) < #(Fintype.piFinset fun _ : I => Y) := by
    exact_mod_cast (Fintype.piFinset_nonempty.2 fun _ => hne).card_pos
  have total := views_le hψ adjoint h0 hY hW
  have real := sum_view Y cell f g (fun _ => 1) L
  have flat := sum_flat (I := I) Y cell f g fun _ => 1
  simp only [Fintype.expect_const, one_mul] at real flat
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card (Fintype.piFinset fun _ => Y), sum_view, sum_flat, ← sub_div,
    abs_div, abs_of_pos hN, div_le_iff₀ hN]
  exact (half_le D _ _ hD (real.symm.trans flat)).trans (by linarith)

end Chars

open Chars in
theorem pieces : Pieces := by
  intro κ β γ _ _ _ A Y cell f g psiY psiW D hne hY hW hD
  classical
  simp only [Envelope, hat_eq] at hY hW
  have h := test_le (ZMod.isPrimitive_stdAddChar q) (adj_dot A) (adj_zero A) hne hY hW D hD
  unfold bound
  exact h

open Chars in
theorem sameSizes : SameSizes := by
  intro κ β γ _ _ _ Y cell f f' g g' D hf hg
  classical
  have h := flat_congr Y cell f g (f' := f') (g' := g') D (fun a i b => by convert hf a i b)
    fun a k c => by convert hg a k c
  convert h <;> rfl

end Common.Regularity
