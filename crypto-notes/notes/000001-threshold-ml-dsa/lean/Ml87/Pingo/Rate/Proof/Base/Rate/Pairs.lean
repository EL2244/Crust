import Ml87.Glaze.Common.Tools.SpectrumTilt
import Ml87.Pingo.Proof.Base.Game.Ramp.Proper
import Ml87.Pingo.Proof.Base.Game.Ramp.Vector
-- A copy of `Pingo.Rate.Proof.Pairs`, cut to what is used here.
/-! # The tilt bound for pairs with independent coefficients, and for weighted sums of Gaussian pairs -/
noncomputable section
namespace Pingo.Rate
open Finset Real Common Common.Spectrum Common.Subgaussian Game.Ramp
open scoped ENNReal

/-- The places of the coefficients. -/
abbrev Place := Fin 15 × Fin 256
/-- One of two values, by the part of a place. -/
def byPart {α : Type} (a b : α) (i : Place) : α := if i.1.val < 7 then a else b
/-- A coefficient, as an additive map. -/
def coeffAt (i : Place) : Pair →+ ℤ where
  toFun x := Pieces.coeff x i.1 i.2
  map_zero' := coeff_zero _ _
  map_add' x y := by unfold Pieces.coeff; split_ifs <;> rfl

theorem mean_places (p1 p2 : PMF ℤ) (g : Place → ℤ → ℝ≥0∞) :
    mean (indep₂ (fun _ => p1) fun _ => p2) (fun x => ∏ i, g i (coeffAt i x)) = ∏ i, mean (byPart p1 p2 i) (g i) := by
  have split (F : Place → ℝ≥0∞) : ∏ i, F i = (∏ c : Fin (7 * 256), F (finProdFinEquiv.symm (⟨c, by omega⟩ : Fin (15 * 256)))) *
      ∏ c : Fin (8 * 256), F (finProdFinEquiv.symm (⟨7 * 256 + c, by omega⟩ : Fin (15 * 256))) := by
    rw [← Equiv.prod_comp finProdFinEquiv.symm]
    exact Fin.prod_univ_add (a := 7 * 256) (b := 8 * 256) _
  simp only [split, Gauss.mean_indep₂]
  simp only [finProdFinEquiv_symm_apply, coeffAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_fst, coeff_snd, mean_mul,
    mean_mul_const, Gauss.mean_each_prod]
  refine congrArg₂ (· * ·) (prod_congr rfl fun c _ => ?_) (prod_congr rfl fun c _ => ?_)
  · rw [byPart, if_pos (by simp only [Fin.coe_divNat]; omega)]
  · rw [byPart, if_neg (by simp only [Fin.coe_divNat]; omega)]

theorem tilt_pair {p1 p2 : PMF ℤ} {f : ℤ → ℝ} {v μ : Place → ℝ} {C : Place → ℝ≥0∞}
    (h : ∀ i, TiltAt (byPart p1 p2 i) f (v i) (μ i) (C i)) :
    Tilt (indep₂ (fun _ => p1) fun _ => p2) (fun x i => f (coeffAt i x)) v μ (∏ i, C i) := fun u => by
  simp only [ofReal_exp_sum]
  rw [mean_places p1 p2 fun i z => .ofReal (exp (-μ i * f z ^ 2 + u i * f z)),
    ENNReal.ofReal_prod_of_nonneg fun i _ => normalTilt_nonneg _ _ _, ← prod_mul_distrib]
  exact prod_le_prod' fun i _ => h i (u i)

/-- A weighted sum of shifted Gaussian pairs, less the shifts. -/
theorem tilt_wide {κ : Type} [Fintype κ] (w : κ → ℝ) {x : ℕ × ℕ} (h1 : 18 ≤ x.1) (h2 : 18 ≤ x.2) (c : κ → Pair) {μ : Place → ℝ}
    (hμ : ∀ i, 0 ≤ μ i ∧ 2 * μ i * ((∑ k, w k ^ 2) * byPart (x.1 : ℝ) x.2 i) ≤ 1) :
    Tilt (indep fun k => (c k + ·) <$> Ramp.wide x) (fun y i => ∑ k, w k * coeffAt i (y k - c k))
      (fun i => (∑ k, w k ^ 2) * byPart (x.1 : ℝ) x.2 i) μ (.ofReal (1 + Gauss.delta 3) ^ (3840 * Fintype.card κ)) := by
  have big : ∀ i, (18 : ℝ) ≤ byPart (x.1 : ℝ) x.2 i := fun i => by unfold byPart; split_ifs <;> assumption_mod_cast
  have := Tilt.sum (P := fun k => (c k + ·) <$> Ramp.wide x) (φ := fun k y i => w k * coeffAt i (y - c k))
    (v := fun k i => w k ^ 2 * byPart (x.1 : ℝ) x.2 i) (μ := μ) (C := fun _ => ∏ _i : Place, .ofReal (1 + Gauss.delta 3))
    (fun k i => mul_nonneg (sq_nonneg _) (by linarith [big i])) (fun k μ' hμ' => by
      refine Tilt.map.2 ?_
      simp only [add_sub_cancel_left]
      refine tilt_pair (f := fun z => w k * z) fun i => ?_
      have s : √(byPart (x.1 : ℝ) x.2 i) ^ 2 = _ := sq_sqrt (by linarith [big i])
      have e : byPart (gauss √x.1) (gauss √x.2) i = gauss √(byPart (x.1 : ℝ) x.2 i) := by unfold byPart; split_ifs <;> rfl
      rw [e]
      have t := tiltAt_gauss (a := 3) (s := √(byPart (x.1 : ℝ) x.2 i)) (w k) (by norm_num) (hμ' i).1 (sqrt_pos.2 (by linarith [big i]))
      rw [s] at t
      refine t ?_
      have a := mul_le_mul (mul_le_mul_of_nonneg_left (hμ' i).2 zero_le_two) (mul_le_mul_of_nonneg_right
        (single_le_sum (f := fun k => w k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)) (by linarith [big i] : 0 ≤ byPart (x.1 : ℝ) x.2 i))
        (mul_nonneg (sq_nonneg _) (by linarith [big i])) (by linarith [(hμ i).1])
      linarith [big i, (hμ i).2]) univ μ fun i => ⟨(hμ i).1, le_rfl⟩
  rw [indep_eq]
  convert this using 1
  · funext y i; rw [Finset.sum_apply]
  · funext i; rw [Finset.sum_apply, sum_mul]
  · simp [pow_mul]
end Pingo.Rate
