import Common.Tools.GaussTheta
import Rime.Proof.Figures.PlanMore
import Rime.Proof.Figures.SampLaw
import Rime.Proof.Figures.SampMask
import Rime.Proof.Lemmas.Sampler.SMain
import Shared.Games.Base.MeanRime
open Common Shared
noncomputable section
namespace Rime.Constants
open Classical Finset Function Shared.Games Shared.GamesRime Rime.Lemmas.Sampler Real
open scoped ENNReal

theorem gauss_DV {num den : ℕ} (h : 0 < (num : ℝ) / den) (y : ℤ) : gauss √(num / den) 0 y = .ofReal (DV num den y) := by
  rw [Gauss.gauss_apply (sqrt_pos.2 h).ne']
  simp only [DV, Gauss.rho, Gauss.theta, sub_zero, sq_sqrt h.le]

theorem gauss₂_apply (s₁ s₂ : ℝ) (x : Pair) : gauss₂ s₁ s₂ x = (∏ i, gauss s₁ 0 (x.1 i)) * ∏ i, gauss s₂ 0 (x.2 i) := by
  unfold gauss₂; rw [samp_pair_apply, each_apply, each_apply]

theorem sampLaw_le {v₁ v₂ : ℕ × ℕ} (hM : strBits (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) ≤ 5440) (x : Pair) :
    sampLaw v₁ v₂ x ≤ .ofReal (1 / (1 - void)) * (unif Strings).map (gaussianSample v₁ v₂) (some x) := by
  set μ := (unif Strings).map (gaussianSample v₁ v₂)
  have hv : μ.toOuterMeasure {y | ¬ (y.isSome = true)} ≤ .ofReal void := by
    rw [show {y : Option Pair | ¬ (y.isSome = true)} = {none} by ext y; cases y <;> simp, PMF.toOuterMeasure_apply_singleton]
    exact samp_none hM
  have h1 : void < 1 := by unfold void; norm_num
  have h0 : 0 ≤ void := by unfold void; positivity
  change (given μ (·.isSome)).map (·.getD 0) x ≤ _
  clear_value μ
  rw [PMF.map_apply, tsum_eq_single (some x) fun y hy => ?_]
  · simpa using given_le hv h0 h1 (some x)
  · cases y with
    | none =>
      have : given μ (·.isSome) none = 0 := by
        by_contra h; simpa using given_support hv h1 none h
      rw [this, ite_self]
    | some y => exact if_neg fun h => hy (by rw [h]; rfl)

theorem void_pow : (1 / (1 - void)) ^ (16384 : ℝ) ≤ exp (16383 * 2 ^ (-118.1 : ℝ)) := by
  have h1 : 1 / (1 - void) ≤ exp (2 * void) := by
    refine le_trans ?_ (add_one_le_exp _)
    unfold void; rw [div_le_iff₀ (by norm_num)]; norm_num
  have h2 : (2 : ℝ) ^ (-118.5 : ℝ) ≤ 2 ^ (-118.1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h3 : (2 : ℝ) ^ (-118.5 : ℝ) = 2 ^ (-119 : ℤ) * √2 := by
    rw [sqrt_eq_rpow, ← rpow_intCast, ← rpow_add two_pos]; norm_num
  have h4 : (1.4 : ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  refine (rpow_le_rpow (by unfold void; norm_num) h1 (by norm_num)).trans ?_
  rw [← exp_mul]
  refine exp_le_exp.2 ?_
  have h5 : (2 : ℝ) ^ (-119 : ℤ) * 1.4 ≤ 2 ^ (-118.1 : ℝ) :=
    (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (h3 ▸ h2)
  have h6 : 2 * void = 2 ^ (-119 : ℤ) := by unfold void; norm_num
  rw [h6]
  have : (0 : ℝ) < 2 ^ (-119 : ℤ) := by positivity
  nlinarith

def InRange (v : ℕ × ℕ) : Prop := 0 < v.2 ∧ v.2 ≤ 4 * v.1 ∧ v.1 ≤ 496 * 4 ^ 12 * v.2
instance : DecidablePred InRange := fun v => by unfold InRange; infer_instance
theorem InRange.pos {v : ℕ × ℕ} (h : InRange v) : 0 < (v.1 : ℝ) / v.2 :=
  div_pos (by exact_mod_cast (by have := h.1; have := h.2.1; omega : 0 < v.1)) (by exact_mod_cast h.1)

theorem one_value {v : ℕ × ℕ} (h : InRange v) : ∑' y : ℤ, ENNReal.ofReal (PV (blk v.1 v.2) y) ^ (16384 : ℝ) *
    gauss √(v.1 / v.2) 0 y ^ (1 - 16384 : ℝ) ≤ .ofReal (exp (16383 * 2 ^ (-92.43 : ℝ))) := by
  have := (S.theoremS16384 v.1 v.2 h.1 h.2.1 h.2.2).1
  rw [show (16384 - 1 : ℝ) = 16383 by norm_num] at this
  refine le_trans (le_of_eq (tsum_congr fun y => ?_)) this
  rw [gauss_DV h.pos, div_eq_mul_inv, ← ENNReal.rpow_neg, neg_sub]

theorem samp_moment {v₁ v₂ : ℕ × ℕ} (hM : strBits (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) ≤ 5440) (h₁ : InRange v₁) (h₂ : InRange v₂) :
    moment 16384 (sampLaw v₁ v₂) (gauss₂ √(v₁.1 / v₁.2) √(v₂.1 / v₂.2)) ≤ .ofReal (exp (16383 * vector)) := by
  let f (v : ℕ × ℕ) (y : ℤ) := ENNReal.ofReal (PV (blk v.1 v.2) y) ^ (16384 : ℝ) * gauss √(v.1 / v.2) 0 y ^ (1 - 16384 : ℝ)
  have c0 : 0 ≤ 1 / (1 - void) := by unfold void; norm_num
  have e : ∀ x : Pair, sampLaw v₁ v₂ x ^ (16384 : ℝ) * gauss₂ √(v₁.1 / v₁.2) √(v₂.1 / v₂.2) x ^ (1 - 16384 : ℝ) ≤
      .ofReal ((1 / (1 - void)) ^ (16384 : ℝ)) * ((∏ i, f v₁ (x.1 i)) * ∏ i, f v₂ (x.2 i)) := fun x => by
    have := (sampLaw_le hM x).trans (mul_le_mul_right (samp_some hM x) _)
    refine (mul_le_mul_left (ENNReal.rpow_le_rpow this (by norm_num)) _).trans (le_of_eq ?_)
    have nt : ∀ {n} (s : ℝ) (z : Fin n → ℤ), ∏ i, gauss s 0 (z i) ≠ ⊤ := fun s z => ENNReal.prod_ne_top fun _ _ => PMF.apply_ne_top _ _
    rw [gauss₂_apply, ENNReal.ofReal_mul (prod_nonneg fun _ _ => Hop.PV_nonneg _ _),
      ENNReal.ofReal_prod_of_nonneg fun _ _ => Hop.PV_nonneg _ _, ENNReal.ofReal_prod_of_nonneg fun _ _ => Hop.PV_nonneg _ _,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_ne_top (nt _ _) (nt _ _), ENNReal.ofReal_rpow_of_nonneg c0 (by norm_num)]
    simp only [f, prod_mul_distrib, ENNReal.prod_rpow_of_nonneg (show (0 : ℝ) ≤ 16384 by norm_num),
      ENNReal.prod_rpow_of_ne_top fun _ _ => PMF.apply_ne_top _ _]
    ring
  refine (ENNReal.tsum_le_tsum e).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod', ]
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [Join.tsum_prod_pi fun (_ : Fin (5 * 256)) => f v₁, Join.tsum_prod_pi fun (_ : Fin (6 * 256)) => f v₂]
  simp only [prod_const, card_univ, Fintype.card_fin]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal void_pow) (mul_le_mul' (pow_le_pow_left' (one_value h₁) _)
    (pow_le_pow_left' (one_value h₂) _))).trans (le_of_eq ?_)
  rw [← pow_add, ← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_nat_mul, ← exp_add]
  unfold vector; congr 2; push_cast; ring

def Fits (v₁ v₂ : ℕ × ℕ) : Prop :=
  2289 + 20 * (ladder v₁.1 v₁.2).sum + 24 * (ladder v₂.1 v₂.2).sum ≤ 5440 ∧ InRange v₁ ∧ InRange v₂
instance (v₁ v₂) : Decidable (Fits v₁ v₂) := by unfold Fits; infer_instance
def FitsDist : PieceDist → Prop | .gauss a b => Fits (a, 256) (b, 256) | .uniform => True
instance : ∀ d, Decidable (FitsDist d) | .gauss a b => inferInstanceAs (Decidable (Fits (a, 256) (b, 256))) | .uniform => isTrue trivial
theorem fits_rows : ∀ ρ ∈ rows, Fits (32 * ρ.V, 1) (ρ.V, 1) ∧ FitsDist ρ.dist := by decide +kernel
theorem fits_lines : ∀ ℓ ∈ lines, (∀ P ∈ ℓ.places, Fits (32 * P.V, 1) (P.V, 1)) ∧ FitsDist ℓ.dist := by
  decide +kernel
theorem fits_dither : Fits (2 ^ 32 - 16, 1) (2 ^ 28, 1) := by decide +kernel
theorem Used.fits {v₁ v₂ : ℕ × ℕ} (h : Used v₁ v₂) : Fits v₁ v₂ := by
  rcases h with ⟨ρ, hρ, h | ⟨a, b, e, h⟩⟩ | ⟨ℓ, hℓ, ⟨P, hP, h⟩ | ⟨a, b, e, h⟩⟩ | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exacts [(fits_rows ρ hρ).1, (e ▸ (fits_rows ρ hρ).2 : FitsDist (.gauss a b)), (fits_lines ℓ hℓ).1 P hP,
    (e ▸ (fits_lines ℓ hℓ).2 : FitsDist (.gauss a b)), fits_dither]

theorem samples : Samples := ⟨fun _ _ h => ⟨samp_none h.fits.1, samp_moment h.fits.1 h.fits.2.1 h.fits.2.2⟩, mask_moment⟩

theorem wide_one (V : ℕ) : wide 1 V 0 = gauss₂ √(32 * V) √V := by
  simp only [wide, gaussAt, gauss₂, Nat.cast_one, one_mul, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
theorem nonces : Nonces := fun V h => by
  have := (samples.1 _ _ h).2
  rw [wide_one]
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_one] using this
end Rime.Constants
