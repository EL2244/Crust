import DealtWrap.Proof.LawForward
import Gyre.Online.Proof.LawView
import Gyre.Online.Proof.RateAsks
/-! # One distribution, valid signatures, and the numbers -/
noncomputable section
namespace DealtWrap
open Classical
open Finset hiding image
open Common hiding law
open Common.Regularity (hi lo hi_of lo_of centred_of cast16 dvd_of_cast hi_lo lo_range hi_add)
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (masks maskSample Short Bounds bounds scale_modq_apply InRange inRange_of_mem passOut pass cOf ctOf rest_eq
  rounded_key makeHint_eq law_bind law_sample law_pure law_map challengeOf_fixed)
open scoped BigOperators ENNReal
open Gyre.Online (mean_unif_scale mean_boxInt fromBox fromBox_injective fromBox_range exists_fromBox card_vec pass_eq pr_eq_law muOf
  passOut_valid geo geo_anti normRate normRate_le)
open Common.Regularity (fine)

theorem nonce_range (xi : Vec 5 (ZMod M)) {m : Pair} (hm : InRange m) (i) :
    -524287 ≤ nonceOf xi m.1 i ∧ nonceOf xi m.1 i ≤ 524288 := by
  have := val_lt_M (xi i); have := hm.1 i
  unfold nonceOf; omega
theorem nonceOf_injective (m : Vec 5 ℤ) : Function.Injective (nonceOf · m) := fun xi xi' h => funext fun i =>
  ZMod.val_injective M (by have := congrFun h i; dsimp only [nonceOf] at this; omega)
theorem nu_nonneg : 0 ≤ nu := by unfold nu; positivity
theorem nu_card : ENNReal.ofReal nu * Fintype.card (Vec 5 (ZMod M)) = Fintype.card (Vec 5 (Fin (1048575 + 1))) := by
  have hq : (0 : ℝ) < M := by unfold M; norm_num
  rw [card_vec, card_vec, ZMod.card, Fintype.card_fin, ← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_pow hq.le,
    ← ENNReal.ofReal_mul nu_nonneg, nu, ← mul_pow, div_mul_cancel₀ _ hq.ne', ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat, show ((1048575 + 1 : ℕ) : ℝ≥0∞) = 2 ^ 20 by norm_num]

attribute [local irreducible] tryOut fitOut passOut
/-- The count for fixed masks and digits. -/
theorem count {H A s k mu m u x σ} (hs : Short s) (hm : InRange m) :
    mean (unif (Vec 5 (ZMod M))) (fun xi => ind (tryOut H A s k mu m xi u = (x, some σ))) = .ofReal nu *
      mean (boxInt 5 (-524287) 1048575) fun y =>
        ind (passOut H A s mu (modq y) = some σ ∧ fitOut H A (image A s) k σ m u = some x) := by
  rw [mean_boxInt]
  refine mean_unif_scale (g := fromBox (n := 5) (-524287) (w := 1048575)) (j := (nonceOf · m.1)) (fromBox_injective _ _)
    (nonceOf_injective _) ENNReal.ofReal_ne_top nu_card ?_ ?_
  · intro xi h
    obtain ⟨v, hv⟩ := exists_fromBox (lo' := -524287) (w := 1048575) (y := nonceOf xi m.1) fun i => by
      have := nonce_range xi hm i; omega
    exact ⟨v, hv, by rw [hv]; exact forward hs hm h⟩
  · rintro v ⟨h1, h2⟩
    exact backward hs hm (fun i => by have := fromBox_range (-524287) v i; omega) h1 h2

theorem oneMass : OneMass := by
  intro H A s k mu x σ hs
  rw [← mean_ind_eq, ← mean_ind_eq (pass ..), ← mean_ind_eq (law (fit ..)), law_sign, pass_eq, law_fit]
  simp only [mean_bind, mean_pure]
  rw [← mean_mul, ← mean_mul]
  refine mean_congr _ fun m hm => ?_
  rw [mean_comm, ← mean_mul, ← mean_mul]
  refine mean_congr _ fun u _ => ?_
  rw [count hs (inRange_of_mem hm), ← mean_mul_const]
  simp only [ind_and]

theorem oneLaw : OneLaw := by
  intro H A s k mu x σ h1 h2
  dsimp only
  rw [pr_eq_law, pr_eq_law, ← mean_ind_true, ← mean_ind_true, law_map, mean_map, mean_ind_eq, oneMass H A s k mu x σ ⟨h1, h2⟩,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal nu_nonneg]
  simp only [law_bind, law_pure, mean_bind, mean_pure, ind_and, mean_mul, mean_mul_const, mean_ind_eq]
  rfl

theorem signs : Signs := by
  intro H a s k m h1 h2
  dsimp only
  rw [pr_eq_law, ← mean_ind_true, show digest (fixedHash H) (PK.of a (image a.2 s)) m =
    pure (muOf H (.of a (image a.2 s)) m) from rfl, pure_bind, law_bind, law_sign]
  simp only [mean_bind, mean_pure]
  rw [mean_congr _ (g' := fun _ => 1) fun mk hm => ?_, mean_const, ENNReal.toReal_one]
  rw [mean_congr _ (g' := fun _ => 1) fun xi _ => ?_, mean_const]
  rw [mean_congr _ (g' := fun _ => 1) fun u _ => ?_, mean_const]
  rcases e : tryOut H a.2 s k (muOf H (.of a (image a.2 s)) m) mk xi u with ⟨x, _ | σ⟩
  · rw [Option.elim_none, law_pure, mean_pure, ind_true]
  · rw [Option.elim_some, passOut_valid ⟨h1, h2⟩ (forward ⟨h1, h2⟩ (inRange_of_mem hm) e).1, law_pure, mean_pure, ind_true]

/-! ## The numbers -/
set_option exponentiation.threshold 2000 in
theorem nu_near : 2.027 < nu ∧ nu < 2.028 := by
  have l : 2027 * 1047997 ^ 1280 < (2 ^ 20) ^ 1280 * 1000 := by decide +kernel
  have u : (2 ^ 20) ^ 1280 * 1000 < 2028 * 1047997 ^ 1280 := by decide +kernel
  rw [nu, div_pow, show (2.027 : ℝ) = 2027 / 1000 by norm_num, show (2.028 : ℝ) = 2028 / 1000 by norm_num,
    div_lt_div_iff₀ (by norm_num) (by positivity), div_lt_div_iff₀ (by positivity) (by norm_num)]
  exact ⟨by exact_mod_cast l, by exact_mod_cast u⟩
theorem nu_range : 1 ≤ nu ∧ nu ≤ 2.04 := ⟨by linarith [nu_near.1], by linarith [nu_near.2]⟩
theorem geo_three {L : ℕ} (hL : 3 ≤ L) : 2.45 ≤ geo L normRate := by
  have h3 : geo 3 (196 / 1000) ≤ geo L (196 / 1000) :=
    sum_le_sum_of_subset_of_nonneg (range_mono hL) fun i _ _ => by positivity
  refine le_trans ?_ (h3.trans (geo_anti L (by norm_num) normRate_le))
  simp only [geo, sum_range_succ, range_zero, sum_empty]; norm_num
theorem nu_le_geo {L : ℕ} (hL : 3 ≤ L) : nu ≤ geo L normRate := by linarith [geo_three hL, nu_near.2]
theorem fine_nonneg (A : Mat) : 0 ≤ fine A := Common.Regularity.Main.meanFine.1 A

theorem small : Small := by
  refine ⟨nu_near, ?_, le_trans (expect_le_expect fun A _ => min_le_min le_rfl ?_) Gyre.Online.small⟩
  · have h : 2.45 ≤ ∑ i ∈ range 3, (1 - normRate) ^ i := geo_three le_rfl
    rw [div_lt_iff₀ (by linarith)]
    linarith [nu_near.2]
  · exact mul_le_mul_of_nonneg_right (by norm_num) (fine_nonneg A)
end DealtWrap
