import Rime.Mldsa87.Proof.Figures.SampLaw
import Rime.Proof.Figures.Samp
open Common Shared
noncomputable section
namespace Rime.Mldsa87.Constants
open Classical Finset Function Shared.Games Shared.GamesRime Rime.Mldsa87.Samp Real
open Rime.Lemmas.Sampler (blk ladder PV bound)
open Rime.Lemmas.Sampler.Hop (PV_nonneg)
open Rime.Constants (samp_pair_apply InRange one_value)
open scoped ENNReal

theorem gaussAt_zero (s₁ s₂ : ℝ) : gaussAt s₁ s₂ 0 = gauss₂ s₁ s₂ := by
  simp only [gaussAt, gauss₂, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]

def voidCap : ℝ := 2 ^ (-119 : ℤ)

theorem gauss₂_apply (s₁ s₂ : ℝ) (x : Pair) : gauss₂ s₁ s₂ x = (∏ i, gauss s₁ 0 (x.1 i)) * ∏ i, gauss s₂ 0 (x.2 i) := by
  unfold gauss₂; rw [samp_pair_apply, each_apply, each_apply]

theorem sampLaw_le {v₁ v₂ : ℕ × ℕ} (hM : strBits (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) ≤ 7616) (x : Pair) :
    sampLaw v₁ v₂ x ≤ .ofReal (1 / (1 - voidCap)) * (unif Strings).map (gaussianSample v₁ v₂) (some x) := by
  set μ := (unif Strings).map (gaussianSample v₁ v₂)
  have hv : μ.toOuterMeasure {y | ¬ (y.isSome = true)} ≤ .ofReal voidCap := by
    rw [show {y : Option Pair | ¬ (y.isSome = true)} = {none} by ext y; cases y <;> simp, PMF.toOuterMeasure_apply_singleton]
    exact none_le hM
  have h1 : voidCap < 1 := by unfold voidCap; norm_num
  have h0 : 0 ≤ voidCap := by unfold voidCap; positivity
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

theorem void_pow : (1 / (1 - voidCap)) ^ (16384 : ℝ) ≤ exp (16383 * 2 ^ (-118.1 : ℝ)) := by
  have h1 : 1 / (1 - voidCap) ≤ exp (1.01 * voidCap) := by
    refine le_trans ?_ (add_one_le_exp _)
    unfold voidCap; rw [div_le_iff₀ (by norm_num)]; norm_num
  have h2 : (2 : ℝ) ^ (-118.5 : ℝ) ≤ 2 ^ (-118.1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h3 : (2 : ℝ) ^ (-118.5 : ℝ) = 2 ^ (-119 : ℤ) * √2 := by
    rw [sqrt_eq_rpow, ← rpow_intCast, ← rpow_add two_pos]; norm_num
  have h4 : (1.4 : ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  refine (rpow_le_rpow (by unfold voidCap; norm_num) h1 (by norm_num)).trans ?_
  rw [← exp_mul]
  refine exp_le_exp.2 ?_
  have h5 : (2 : ℝ) ^ (-119 : ℤ) * 1.4 ≤ 2 ^ (-118.1 : ℝ) :=
    (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (h3 ▸ h2)
  unfold voidCap
  have : (0 : ℝ) < 2 ^ (-119 : ℤ) := by positivity
  nlinarith

theorem moment_le {v₁ v₂ : ℕ × ℕ} (hM : strBits (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) ≤ 7616) (h₁ : InRange v₁) (h₂ : InRange v₂) :
    moment 16384 (sampLaw v₁ v₂) (gauss₂ √(v₁.1 / v₁.2) √(v₂.1 / v₂.2)) ≤ .ofReal (exp (16383 * (3840 * 2 ^ (-92.43 : ℝ) + 2 ^ (-118.1 : ℝ)))) := by
  let f (v : ℕ × ℕ) (y : ℤ) := ENNReal.ofReal (PV (blk v.1 v.2) y) ^ (16384 : ℝ) * gauss √(v.1 / v.2) 0 y ^ (1 - 16384 : ℝ)
  have c0 : 0 ≤ 1 / (1 - voidCap) := by unfold voidCap; norm_num
  have e : ∀ x : Pair, sampLaw v₁ v₂ x ^ (16384 : ℝ) * gauss₂ √(v₁.1 / v₁.2) √(v₂.1 / v₂.2) x ^ (1 - 16384 : ℝ) ≤
      .ofReal ((1 / (1 - voidCap)) ^ (16384 : ℝ)) * ((∏ i, f v₁ (x.1 i)) * ∏ i, f v₂ (x.2 i)) := fun x => by
    have := (sampLaw_le hM x).trans (mul_le_mul_right (some_le hM x) _)
    refine (mul_le_mul_left (ENNReal.rpow_le_rpow this (by norm_num)) _).trans (le_of_eq ?_)
    have nt : ∀ {n} (s : ℝ) (z : Fin n → ℤ), ∏ i, gauss s 0 (z i) ≠ ⊤ := fun s z => ENNReal.prod_ne_top fun _ _ => PMF.apply_ne_top _ _
    rw [gauss₂_apply, ENNReal.ofReal_mul (prod_nonneg fun _ _ => PV_nonneg _ _),
      ENNReal.ofReal_prod_of_nonneg fun _ _ => PV_nonneg _ _, ENNReal.ofReal_prod_of_nonneg fun _ _ => PV_nonneg _ _,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_ne_top (nt _ _) (nt _ _), ENNReal.ofReal_rpow_of_nonneg c0 (by norm_num)]
    simp only [f, prod_mul_distrib, ENNReal.prod_rpow_of_nonneg (show (0 : ℝ) ≤ 16384 by norm_num),
      ENNReal.prod_rpow_of_ne_top fun _ _ => PMF.apply_ne_top _ _]
    ring
  refine (ENNReal.tsum_le_tsum e).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod', ]
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [Join.tsum_prod_pi fun (_ : Fin (7 * 256)) => f v₁, Join.tsum_prod_pi fun (_ : Fin (8 * 256)) => f v₂]
  simp only [prod_const, card_univ, Fintype.card_fin]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal void_pow) (mul_le_mul' (pow_le_pow_left' (one_value h₁) _)
    (pow_le_pow_left' (one_value h₂) _))).trans (le_of_eq ?_)
  rw [← pow_add, ← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_nat_mul, ← exp_add]
  congr 2; push_cast; ring

theorem samp_le {v₁ v₂ : ℕ × ℕ} (h₁ : InRange v₁) (h₂ : InRange v₂) {X : Strings} {x : Pair} (hx : x ∈ gaussianSample v₁ v₂ X) :
    (∀ i, |x.1 i| ≤ bound v₁.1 v₁.2) ∧ ∀ i, |x.2 i| ≤ bound v₂.1 v₂.2 := by
  have e : ∀ k < 3840, (sampleVec X.bit (blk v₁.1 v₁.2) (blk v₂.1 v₂.2)).1.getD k 0 =
      (value (X.bit (k % 256 % 64)) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) (4 * (k / 256) + k % 256 / 64)).1 := fun k hk => by
    unfold sampleVec
    rw [Samp.getD_out _ k hk]
  unfold gaussianSample at hx
  dsimp only at hx
  split_ifs at hx
  · cases hx
  obtain rfl := Option.some_injective _ hx
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> dsimp only <;> rw [e _ (by omega)]
  · exact bound_holds _ _ h₁.1 h₁.2.1 h₁.2.2 _ _ _ _ (if_pos (by omega))
  · exact bound_holds _ _ h₂.1 h₂.2.1 h₂.2.2 _ _ _ _ (if_neg (by omega))

variable {v₁ v₂ : ℕ × ℕ} (hM : 3057 + 28 * (ladder v₁.1 v₁.2).sum + 32 * (ladder v₂.1 v₂.2).sum ≤ 7616)
include hM
theorem samp_none : ((unif Strings).map (gaussianSample v₁ v₂)) none ≤ .ofReal (2 ^ (-119 : ℤ)) := none_le hM
theorem samp_support {x : Pair} (hx : x ∈ (sampLaw v₁ v₂).support) : ∃ X, x ∈ gaussianSample v₁ v₂ X := by
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
  have hv : ((unif Strings).map (gaussianSample v₁ v₂)).toOuterMeasure {y | ¬ (y.isSome = true)} ≤ .ofReal voidCap := by
    rw [show {y : Option Pair | ¬ (y.isSome = true)} = {none} by ext y; cases y <;> simp, PMF.toOuterMeasure_apply_singleton]
    exact none_le hM
  have h1 : voidCap < 1 := by unfold voidCap; norm_num
  have h0 : 0 ≤ voidCap := by unfold voidCap; positivity
  obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 (given_support hv h1 o ho)
  have hy : ((unif Strings).map (gaussianSample v₁ v₂)) (some y) ≠ 0 := fun z => ho (le_antisymm
    ((given_le hv h0 h1 (some y)).trans (by rw [z, mul_zero])) zero_le)
  obtain ⟨X, -, hX⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  exact ⟨X, hX⟩
variable (h₁ : 0 < v₁.2 ∧ v₁.2 ≤ 4 * v₁.1 ∧ v₁.1 ≤ 496 * 4 ^ 12 * v₁.2) (h₂ : 0 < v₂.2 ∧ v₂.2 ≤ 4 * v₂.1 ∧ v₂.1 ≤ 496 * 4 ^ 12 * v₂.2)
include h₁ h₂
theorem samp_moment : moment 16384 (sampLaw v₁ v₂) (gauss₂ √(v₁.1 / v₁.2) √(v₂.1 / v₂.2)) ≤
    .ofReal (exp (16383 * (3840 * 2 ^ (-92.43 : ℝ) + 2 ^ (-118.1 : ℝ)))) := moment_le hM h₁ h₂
theorem samp_bound {x : Pair} (hx : x ∈ (sampLaw v₁ v₂).support) :
    (∀ i, |x.1 i| ≤ bound v₁.1 v₁.2) ∧ ∀ i, |x.2 i| ≤ bound v₂.1 v₂.2 :=
  let ⟨_, h⟩ := samp_support hM hx; samp_le h₁ h₂ h
end Rime.Mldsa87.Constants
