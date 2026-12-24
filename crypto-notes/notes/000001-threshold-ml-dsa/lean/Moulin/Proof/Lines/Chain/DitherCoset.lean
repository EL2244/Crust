import Common.Smoothing.Proof.Kernel
import Common.Smoothing.Proof.Law
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Gauss.Numbers.Normal
import MoulinMajority.Lines.Model.Functions
open Common.Smoothing Shared.Gauss.Numbers
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain.Dither
open Classical Function Shared.Games Common
open scoped ENNReal
open Shared.Gauss.Numbers (RealPair gaussAt onCoset dens ix vq abar)
open Common.Smoothing (N wt blocks cosetSum barA red)
open Real (pi)
variable {f₁ f₂ s₁ s₂ : ℝ} {A : Common.Mat}

def normal (s₁ s₂ : ℝ) (μ : RealPair) (y : Pair) : ℝ≥0∞ :=
  (∏ k, .ofReal (dens s₁ (y.1 k - μ.1 k))) * ∏ k, .ofReal (dens s₂ (y.2 k - μ.2 k))
attribute [local instance 2000] Classical.propDecidable in
def total (s₁ s₂ : ℝ) (A : Common.Mat) (μ : RealPair) (w : Vec 6 Fq) : ℝ≥0∞ := ∑' y, if image A y = w then normal s₁ s₂ μ y else 0
def count : ℝ≥0∞ := (q : ℝ≥0∞) ^ 1536
theorem count_ne_zero : count ≠ 0 := pow_ne_zero _ (by norm_num)
theorem count_ne_top : count ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
theorem count_real : count = .ofReal ((q : ℝ) ^ 1536) := by
  rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, count]
theorem card_fun (n m : ℕ) [NeZero m] (i : Fintype (Fin n → ZMod m)) : @Fintype.card _ i = m ^ n := by
  rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
theorem unif_w (w : Vec 6 Fq) : unif (Vec 6 Fq) w = count⁻¹ := by
  rw [PMF.uniformOfFintype_apply, card_fun, Nat.cast_pow, count]
attribute [irreducible] count

theorem gauss_dens {s : ℝ} (hs : 0 < s) (u : ℝ) (y : ℤ) :
    gauss s u y = .ofReal (s * √(2 * pi) / Gauss.theta s u) * .ofReal (dens s (y - u)) := by
  have := Gauss.theta_pos hs u
  have := Real.pi_pos
  rw [Gauss.gauss_apply hs.ne', ← ENNReal.ofReal_mul (by positivity), dens]; congr 1; field_simp
theorem gaussAt_normal (h₁ : 0 < s₁) (h₂ : 0 < s₂) (μ : RealPair) : ∃ c, ∀ y, gaussAt s₁ s₂ μ y = c * normal s₁ s₂ μ y :=
  ⟨(∏ k, .ofReal (s₁ * √(2 * pi) / Gauss.theta s₁ (μ.1 k))) * ∏ k, .ofReal (s₂ * √(2 * pi) / Gauss.theta s₂ (μ.2 k)), fun y => by
    rw [gaussAt, pair_apply, each_apply, each_apply, normal, mul_mul_mul_comm, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    exact congrArg₂ _ (Finset.prod_congr rfl fun k _ => gauss_dens h₁ _ _) (Finset.prod_congr rfl fun k _ => gauss_dens h₂ _ _)⟩
attribute [local instance 2000] Classical.propDecidable in
theorem onCoset_apply (h₁ : 0 < s₁) (h₂ : 0 < s₂) (A : Common.Mat) (μ w y) : onCoset A (gaussAt s₁ s₂ μ) w y =
    (if image A y = w then normal s₁ s₂ μ y else 0) * (total s₁ s₂ A μ w)⁻¹ := by
  obtain ⟨c, h⟩ := gaussAt_normal h₁ h₂ μ
  obtain ⟨x, hx⟩ := image_surjective A w
  obtain ⟨e, h0, h1⟩ := eq_wP (p := onCoset A (gaussAt s₁ s₂ μ) w)
    (f := fun y => if image A y = w then normal s₁ s₂ μ y else 0)
    (c := (∑' y, if image A y = w then gaussAt s₁ s₂ μ y else 0)⁻¹ * c) fun y => by
      rw [onCoset, given_apply ⟨x, hx, gaussAt_ne_zero h₁ h₂ μ x⟩, mul_assoc]
      refine congrArg _ ?_
      by_cases e : image A y = w
      · simp only [if_pos e, h]
      · simp only [if_neg e, mul_zero]
  rw [e, wP_apply h0 h1, total]

theorem tsum_fibres {α β : Type} (f : α → β) (g : α → ℝ≥0∞) : ∑' a, g a = ∑' b, ∑' a, if f a = b then g a else 0 := by
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun a => by rw [tsum_eq_single (f a) fun b hb => if_neg (Ne.symm hb), if_pos rfl]
theorem N_dens {s : ℝ} (hs : 0 < s) (t : ℝ) : N (s ^ 2) t = dens s t := by
  rw [N, dens, Gauss.rho, mul_comm (2 * pi), Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
theorem normal_wt (h₁ : 0 < s₁) (h₂ : 0 < s₂) (μ y) :
    normal s₁ s₂ μ y = .ofReal (wt (blocks (s₁ ^ 2) (s₂ ^ 2)) (ix μ) (ix y)) := by
  rw [wt, ENNReal.ofReal_prod_of_nonneg fun _ _ => cs_N_nonneg _ _, Fintype.prod_sum_type, normal,
    ← finProdFinEquiv.prod_comp, ← (finProdFinEquiv (m := 6) (n := 256)).prod_comp]
  exact congrArg₂ _ (Finset.prod_congr rfl fun k _ => congrArg _ (N_dens h₁ _).symm)
    (Finset.prod_congr rfl fun k _ => congrArg _ (N_dens h₂ _).symm)
theorem total_eq (h₁ : 0 < s₁) (h₂ : 0 < s₂) (A μ w) :
    total s₁ s₂ A μ w = .ofReal (cosetSum (barA A) (blocks (s₁ ^ 2) (s₂ ^ 2)) (ix μ) (vq w)) := by
  have pos := blocks_pos (pow_pos h₁ 2) (pow_pos h₂ 2)
  have nn (z) := wt_nonneg (blocks (s₁ ^ 2) (s₂ ^ 2)) (ix μ) z
  refine (tsum_congr fun y => ?_).trans
    ((tsum_coset A w fun z => .ofReal (wt (blocks (s₁ ^ 2) (s₂ ^ 2)) (ix μ) z)).trans ?_)
  · by_cases e : image A y = w
    · rw [if_pos e, if_pos e, normal_wt h₁ h₂]
    · rw [if_neg e, if_neg e]
  rw [cosetSum, ENNReal.ofReal_tsum_of_nonneg (fun z => by split_ifs; exacts [nn z, le_rfl])
      (Summable.of_nonneg_of_le (fun z => by split_ifs; exacts [nn z, le_rfl]) (fun z => by split_ifs; exacts [le_rfl, nn z])
        (summable_wt pos (ix μ)))]
  refine tsum_congr fun z => ?_
  by_cases e : abar A z = vq w
  · rw [if_pos e, if_pos (show Matrix.mulVec (barA A) (red z) = vq w from e)]; rfl
  · rw [if_neg e, if_neg (show ¬ Matrix.mulVec (barA A) (red z) = vq w from e), ENNReal.ofReal_zero]
variable (G : Good (f₁ ^ 2) (f₂ ^ 2) A) (p₁ : 0 < f₁) (p₂ : 0 < f₂) (h₁ : f₁ ≤ s₁) (h₂ : f₂ ≤ s₂)
include G p₁ p₂ h₁ h₂
theorem total_near (μ w) : .ofReal (1 - 1 / 2 ^ 240) ≤ count * total s₁ s₂ A μ w ∧
    count * total s₁ s₂ A μ w ≤ .ofReal (1 + 1 / 2 ^ 240) := by
  have := abs_le.1 (G (blocks (s₁ ^ 2) (s₂ ^ 2))
    (fun i => by cases i; exacts [pow_le_pow_left₀ p₁.le h₁ 2, pow_le_pow_left₀ p₂.le h₂ 2]) (ix μ) (vq w))
  rw [total_eq (p₁.trans_le h₁) (p₂.trans_le h₂), count_real, ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _)]
  exact ⟨ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.2 (neg_le_sub_iff_le_add.1 this.1)),
    ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.1 this.2)⟩
theorem normal_le_gaussAt (μ y) : normal s₁ s₂ μ y ≤ .ofReal (1 + 1 / 2 ^ 240) * gaussAt s₁ s₂ μ y := by
  obtain ⟨c, h⟩ := gaussAt_normal (p₁.trans_le h₁) (p₂.trans_le h₂) μ
  have all : ∑' y, normal s₁ s₂ μ y ≤ .ofReal (1 + 1 / 2 ^ 240) := calc
    _ = ∑' w, total s₁ s₂ A μ w := tsum_fibres (image A) _
    _ ≤ ∑' w, unif (Vec 6 Fq) w * .ofReal (1 + 1 / 2 ^ 240) := ENNReal.tsum_le_tsum fun w => by
      rw [unif_w, ← one_mul (total ..), ← ENNReal.inv_mul_cancel count_ne_zero count_ne_top, mul_assoc]
      exact mul_le_mul_right (total_near G p₁ p₂ h₁ h₂ μ w).2 _
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  calc normal s₁ s₂ μ y = (c * ∑' y, normal s₁ s₂ μ y) * normal s₁ s₂ μ y := by rw [total_of_prop h, one_mul]
    _ = (∑' y, normal s₁ s₂ μ y) * gaussAt s₁ s₂ μ y := by rw [h, mul_comm c, mul_assoc]
    _ ≤ _ := mul_le_mul_left all _
end Moulin.Proof.Lines.Chain.Dither
