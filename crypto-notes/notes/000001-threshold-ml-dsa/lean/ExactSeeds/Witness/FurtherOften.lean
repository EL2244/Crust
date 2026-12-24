import ExactSeeds.Proof.FurtherOften
import ExactSeeds.Proof.FurtherSizes
import Nunatak.Band.Witness.Calm
/-! # Witnesses for the premise on calm challenges

The premise holds for every hash if `t₀` is small, and for a share of stock keys under a hash with one value. It fails for
some short key. -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Further
open Common hiding law
open Finset hiding image
open scoped BigOperators ENNReal

/-- Witness: if no coefficient of `t₀` is above 285 in size, all challenges are calm, for every hash and message. -/
theorem calm_of_small (H : Bytes → Out) {t : Vec 6 Fq} (mu : Bytes) (h : size (low t) ≤ 285) : calm H t mu = 1 := by
  refine (expect_congr rfl fun w1 _ => if_pos ?_).trans (expect_const univ_nonempty _)
  have := sum_le_card_nsmul univ _ (49 * (285 : ℕ) : ℤ) fun k _ =>
    abs_scale_challenge (H (take 48 (H (mu ++ w1Encode w1)))) (low t) _ (size_le_iff_abs.1 h) k
  rw [card_univ, Fintype.card_fin] at this
  rw [spread, div_le_iff₀ (by norm_num)]
  exact_mod_cast this.trans (by norm_num)
/-- Witness: under each short key with `s₁ = 0` all challenges are calm, for every hash, matrix and message. -/
theorem calm_no_first (H : Bytes → Out) (A : Mat) {s₂ : Vec 6 ℤ} (mu : Bytes) (h : size s₂ ≤ 4) :
    calm H (image A (0, s₂)) mu = 1 := by
  refine calm_of_small H mu (size_le_iff_abs.2 fun k => ?_)
  have b := abs_le.1 (size_le_iff_abs.1 h k)
  have v : (((s₂ k : ℤ) : Fq).val : ℤ) = s₂ k % 8380417 := ZMod.val_intCast _
  have e : image A (0, s₂) k = (s₂ k : ℤ) := by rw [Common.image, modq_zero, app_zero, zero_add]; rfl
  have w : s₂ k % 8380417 = s₂ k ∨ s₂ k % 8380417 = s₂ k + 8380417 := by omega
  rw [low_form, e, v, modpm, abs_le]
  clear v e h
  rcases w with w | w <;> rw [w] <;> split_ifs <;> omega

/-- Under a hash with the one value `o`, the share of calm challenges is 1 or 0. -/
theorem calm_const (o : Out) (t : Vec 6 Fq) (mu : Bytes) :
    calm (fun _ => o) t mu = if ∑ k, |scale (sampleInBall o) (low t) k| ≤ 21504000 then 1 else 0 := by
  refine (expect_congr rfl fun w1 _ => if_congr ?_ rfl rfl).trans (expect_const univ_nonempty _)
  rw [spread, div_le_iff₀ (by norm_num), show (14000 * 1536 : ℝ) = (21504000 : ℤ) by norm_num, Int.cast_le]
/-- Witness: under a hash with one value and for `f ≤ 12`, a share of at least 0.035 of uniform matrices and stock keys meets both
premises of the bound `2^-70`, on every message. -/
theorem usual_keys (o : Out) {f : ℕ} (hf : f ≤ 12) : 0.035 ≤ 𝔼 A : Mat, (Stock.key.toOuterMeasure
    {s | Regular ((f + 1) * 1023) A ∧ ∀ mu, 3 / 4 ≤ calm (fun _ => o) (image A s) mu}).toReal := by
  let D (t : Vec 6 Fq) : ℤ := ∑ k, |scale (sampleInBall o) (low t) k|
  let g (t : Vec 6 Fq) : ℝ := if D t ≤ 21504000 then 0 else 1
  have flat : 𝔼 t, g t ≤ 20650000 / 21504000 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right (Nunatak.Band.RateProof.size_mean fun _ => o) (by norm_num))
    rw [expect_div]
    refine expect_le_expect fun t _ => ?_
    have z : (0 : ℝ) ≤ D t := Int.cast_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
    show g t ≤ D t / 21504000
    simp only [g]
    split_ifs with c
    · exact div_nonneg z (by norm_num)
    · rw [one_le_div (by norm_num)]; exact_mod_cast (not_le.1 c).le
  have keys := Nunatak.Protocol.RateProof.key_mean_le g (fun t => by simp only [g]; split_ifs <;> norm_num)
    fun t => by simp only [g]; split_ifs <;> norm_num
  have one (A : Mat) : 1 - (if Regular ((f + 1) * 1023) A then 0 else 1) -
      (mean Stock.key fun s => .ofReal (g (image A s))).toReal ≤ (Stock.key.toOuterMeasure
        {s | Regular ((f + 1) * 1023) A ∧ ∀ mu, 3 / 4 ≤ calm (fun _ => o) (image A s) mu}).toReal := by
    split_ifs with r
    · have e (s : Pair) : ENNReal.ofReal (g (image A s)) = ind (¬ D (image A s) ≤ 21504000) := by
        simp only [g]
        split_ifs with c
        · rw [ind_neg (not_not.2 c), ENNReal.ofReal_zero]
        · rw [ind_pos c, ENNReal.ofReal_one]
      have sum := congrArg ENNReal.toReal (mean_ind_add_not Stock.key fun s => D (image A s) ≤ 21504000)
      rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ENNReal.toReal_one] at sum
      have le := ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_ind_mono Stock.key
        (E' := fun s => Regular ((f + 1) * 1023) A ∧ ∀ mu, 3 / 4 ≤ calm (fun _ => o) (image A s) mu)
        fun s _ (c : D (image A s) ≤ 21504000) => ⟨r, fun mu => by rw [calm_const, if_pos c]; norm_num⟩)
      simp only [e]
      rw [← mean_ind]
      linarith
    · rw [sub_self, zero_sub]
      exact (neg_nonpos.2 ENNReal.toReal_nonneg).trans ENNReal.toReal_nonneg
  refine le_trans ?_ (expect_le_expect fun A _ => one A)
  rw [expect_sub_distrib, expect_sub_distrib, expect_const univ_nonempty]
  have tiny : (1 : ℝ) / 2 ^ 116 ≤ 0.0001 := by norm_num
  linarith [Proof.usual f hf]

open Nunatak.Band.Witness.Calm in
/-- Control: under the hash whose every byte is 0, some matrix and stock key have no calm challenge on any message. -/
theorem never_calm : ∃ (A : Mat) (s : Pair), s ∈ Stock.key.support ∧ ∀ mu, calm (fun _ _ => 0) (image A s) mu = 0 :=
  ⟨A0, s0, s0_mem, fun mu => by rw [image0]; exact (calm_const _ t0 mu).trans (if_neg notCalm)⟩
end ExactSeeds.Witness
