import Ogive.Proof.Plan.Grid
import RimeCapped.Proof.BasicsGrid
import Rime.Proof.Figures.Smooth
import Rime.Proof.Figures.Samp
import Common.Ladder.Proof.Convolve
import Common.Tools.GaussMass
/-! # An exact draw on a good matrix: its masses, the chance to keep it, and the law of a kept draw -/
noncomputable section
namespace Ogive.Ints
open Classical Function Common Real
open Finset hiding image
open scoped ENNReal
open Rime.Constants (wide Good ec)
open RimeCapped hiding Row Draws
namespace Kept
variable {ρ : Row} {A : Mat}

theorem draw_prod (y : Pair) : exactDraw ρ A (some y) = (∏ i, gauss √(32 * ρ.V) 0 (y.1 i)) *
    ∏ p, roundTo ρ.step ρ.V ρ.norm (A.app (modq y.1) p) 0 (some (y.2 p)) := by
  rw [← mean_ind_eq, exactDraw, mean_bind', mean, tsum_eq_single y.1, Gauss.each_eq, ← every_each_some, map_apply', mean_bind']
  · refine congrArg₂ (· * ·) rfl (mean_congr _ fun x _ => (mean_pure' _ _).trans (ind_congr ?_))
    cases every x <;> simp [Prod.ext_iff]
  · intro z hz
    rw [mean_bind', mean_congr (g' := fun _ => 0), mean_const, mul_zero]
    refine fun x _ => (mean_pure' _ _).trans (ind_neg ?_)
    cases every x <;> simp [Prod.ext_iff, hz]
theorem one_le_total {v : ℝ} (hv : 0 < v) : 1 ≤ total v 0 := by
  have h := Gauss.le_theta_zero (sqrt_pos.2 hv)
  rw [total]
  simp only [dens_eq_rho hv]
  rw [tsum_div_const, one_le_div (by positivity), sqrt_mul (by positivity), mul_comm]
  exact h
/-- The factor between the mass of a draw and the Gaussian mass. -/
def factor (ρ : Row) : ℝ≥0∞ := .ofReal (total ρ.V 0 / ρ.norm) ^ 1536
/-- The image lies on the grid. -/
def Lies (ρ : Row) (A : Mat) (y : Pair) : Prop := ∀ p, OnGrid ρ.step (image A y p)
theorem draw_some (hV : 0 < ρ.V) (h : ∀ a, normaliser ρ.step ρ.V a ≤ ρ.norm) (y : Pair) :
    exactDraw ρ A (some y) = if Lies ρ A y then factor ρ * wide 1 ρ.V 0 y else 0 := by
  have v : (0 : ℝ) < ρ.V := Nat.cast_pos.2 hV
  have N := pos_of_normaliser_le v (h 0)
  have T := total_pos v 0
  have g (p) : A.app (modq y.1) p + (y.2 p : Fq) = image A y p := by simp [image, modq]
  rw [draw_prod, Rime.Constants.wide_one, Rime.Constants.gauss₂_apply]
  simp only [roundTo_some v (h _), g]
  by_cases c : Lies ρ A y
  swap
  · obtain ⟨p, hp⟩ := not_forall.1 c
    rw [if_neg c, prod_eq_zero (mem_univ p) (if_neg hp), mul_zero]
  have e (x : ℤ) : ENNReal.ofReal (dens ρ.V (x - 0) / ρ.norm) = .ofReal (total ρ.V 0 / ρ.norm) * gauss √ρ.V 0 x := by
    rw [gauss_sqrt v, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  simp only [if_pos c, if_pos (c _), e]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_left_comm, factor]

/-! ## The chance of the grid -/
theorem mean_all {β : Type} [Fintype β] [Nonempty β] (n : ℕ) (E : β → Prop) :
    mean (unif (Fin n → β)) (fun w => ind (∀ p, E (w p))) = mean (unif β) (fun t => ind (E t)) ^ n := by
  have e (w : Fin n → β) : ind (∀ p, E (w p)) = ∏ p, ind (E (w p)) := by
    by_cases c : ∀ p, E (w p)
    · simp [ind_pos c, ind_pos (c _)]
    · obtain ⟨i, hi⟩ := not_forall.1 c
      rw [ind_neg c, prod_eq_zero (mem_univ i) (ind_neg hi)]
  simp only [e]
  rw [← Ladder.each_unif, Gauss.mean_each_prod _ fun _ t => ind (E t), prod_const, card_univ, Fintype.card_fin]
theorem one_place {L : ℕ} (d : L ∣ 523776) :
    ENNReal.ofReal (16 * L / q) ≤ mean (unif Fq) fun t => ind (OnGrid (523776 / L) t) := by
  have m : 523776 / L * L = 523776 := Nat.div_mul_cancel d
  generalize 523776 / L = D at m ⊢
  have D0 : 0 < D := Nat.pos_of_ne_zero fun z => by simp [z] at m
  have lt (k : Fin (16 * L)) : D * k.val < q - 1 := by
    have := k.2
    calc _ < D * (16 * L) := by gcongr
      _ = _ := by rw [mul_left_comm, m]; rfl
  let f (k : Fin (16 * L)) : Fq := (D * k.val : ℕ)
  have val (k) : (f k).val = D * k.val := ZMod.val_cast_of_lt ((lt k).trans_le (Nat.sub_le _ _))
  have inj : Injective f := fun a b e => Fin.ext (Nat.eq_of_mul_eq_mul_left D0 (by rw [← val, ← val, e]))
  refine le_trans (le_of_eq ?_) (ENNReal.tsum_comp_le_tsum_of_injective inj _)
  have hit (k) : ind (OnGrid D (f k)) = 1 := ind_pos (by rw [OnGrid, val]; exact ⟨Dvd.intro _ rfl, lt k⟩)
  simp only [hit, unif_apply, mul_one, ZMod.card]
  rw [tsum_fintype, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_div_of_pos (by norm_num [q]), ← div_eq_mul_inv,
    ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (16 * L), Nat.cast_mul]
  rfl
theorem ec_pos : 0 < ec := by
  have := Rime.Constants.eps_nonneg; have := Rime.Constants.eps_le_third
  exact div_pos (by linarith) (by linarith)
theorem grid_ge (hV : 1183 ^ 2 ≤ ρ.V) (d : ρ.L ∣ 523776) (G : Good A) :
    .ofReal ((16 * ρ.L / q) ^ 1536 / ec) ≤ (wide 1 ρ.V 0).toOuterMeasure {y | Lies ρ A y} := by
  have a := mean_law_le (fun w => (Rime.Constants.flat A 1 ρ.V 0 G le_rfl hV w).2) fun w => ind (∀ p, OnGrid ρ.step (w p))
  rw [mean_all, mean_map, mean_ind] at a
  rw [ENNReal.ofReal_div_of_pos ec_pos, ENNReal.ofReal_pow (by positivity)]
  exact ENNReal.div_le_of_le_mul' ((pow_le_pow_left' (one_place d) _).trans a)
theorem isSome_draw (hV : 0 < ρ.V) (h : ∀ a, normaliser ρ.step ρ.V a ≤ ρ.norm) :
    (Option.isSome <$> exactDraw ρ A) true = factor ρ * (wide 1 ρ.V 0).toOuterMeasure {y | Lies ρ A y} := by
  rw [isSome_true, ← mean_ind, mean, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [draw_some hV h, ind]
  split_ifs <;> simp
end Kept
open Kept

theorem kept : Kept := fun ρ A hV hL G hA => by
  obtain ⟨d, h, -⟩ := G.resolve_left hL
  have V0 : 0 < ρ.V := lt_trans (by norm_num) hV
  have v : (0 : ℝ) < ρ.V := Nat.cast_pos.2 V0
  have N := pos_of_normaliser_le v (h 0)
  have T := one_le_total v
  have g := grid_ge hV.le d hA
  have L0 : (0 : ℝ) < 16 * ρ.L / q := div_pos (by positivity) (by norm_num [q])
  have g0 := ((ENNReal.ofReal_pos.2 (div_pos (pow_pos L0 _) ec_pos)).trans_le g).ne'
  have f0 : factor ρ ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have f1 : factor ρ ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have s := isSome_draw (A := A) V0 h
  refine ⟨?_, PMF.ext fun y => ?_⟩
  · rw [s]
    refine le_trans ?_ (mul_le_mul_right g _)
    rw [factor, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_div_assoc, ← mul_pow]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) ec_pos.le)
    rw [← div_div, mul_comm (_ / ρ.norm), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right L0.le T) N.le
  · have e : (fun y => ρ.OnGrid (image A y)) = Lies ρ A := funext fun y => propext (or_iff_right hL)
    rw [sure_apply (s.trans_ne (mul_ne_zero f0 g0)), draw_some V0 h, s, Row.exactNonce, e, given_apply g0]
    split_ifs
    · rw [ENNReal.mul_div_mul_left _ _ f0 f1, div_eq_mul_inv]
    · simp
end Ogive.Ints
