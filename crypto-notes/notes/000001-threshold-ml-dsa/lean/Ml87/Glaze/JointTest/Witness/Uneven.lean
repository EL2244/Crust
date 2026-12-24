import Ml87.Glaze.JointTest.Proof.NonceMatrix
import Ml87.Glaze.JointTest.Witness.Smoothing
-- A copy of `JointTest.Witness.Uneven` at the constants of ML-DSA-87.
/-! # Smoothing is needed: the image of a nonce at the zero matrix -/
noncomputable section
namespace JointTest.Witness
open Finset Glaze JointTest.Proof Matrix
open Common hiding Vec
open scoped ENNReal
set_option exponentiation.threshold 5000

/-- Control on the premise of `ImageFlat`. Take the zero matrix and a signer with the rest 0 whose nonce has independent coefficients of deviations
from 3 to `10⁶`. The latent then has no effect. The image 0 is over `2²⁰⁰⁰` times as likely as under the uniform law on the kept images, so the bound that the game on attempts
reads fails at each factor up to `2²⁰⁰⁰`. The noise is positive definite, and it does not smooth the cosets within one half. -/
def SmoothNeeded : Prop := ∀ (m : ℕ) (P : Party (15 * 256) m) (g : Vec (m + 1)) (s : Fin (15 * 256) → ℝ) (some : (images 0).good.Nonempty),
  (∀ i, 3 ≤ s i ∧ s i ≤ 10 ^ 6) → P.rest = 0 → P.cov = diagonal (fun i => s i ^ 2) →
  2 ^ 2000 * PMF.uniformOfFinset _ some 0 < ((nonceLaw (images 0) P g).map (images 0).image) 0 ∧
  (∀ k ≤ 2 ^ 2000, ¬ RatioLe k ((nonceLaw (images 0) P g).map (images 0).image) (.uniformOfFinset _ some)) ∧
  (noise P).PosDef ∧ ∀ η ≤ 1 / 2, ¬ (images 0).Smooth (noise P) η

theorem zero_ne : (0 : Fq) ≠ -1 :=
  haveI : Fact (1 < q) := ⟨by norm_num [q]⟩
  (neg_ne_zero.2 one_ne_zero).symm
theorem card_avoid {α : Type} [Fintype α] (a : α) (n : ℕ) (S : Finset (Fin n → α)) (h : ∀ w, w ∈ S ↔ ∀ i, w i ≠ a) :
    #S = (Fintype.card α - 1) ^ n := by
  classical
  have e : S = Fintype.piFinset fun _ => univ.erase a := Finset.ext fun w => by simp [h]
  rw [e, Fintype.card_piFinset, prod_const, card_erase_of_mem (mem_univ _), card_univ, card_univ, Fintype.card_fin]
theorem unif_kept {k : ℕ} {S : Finset (Common.Vec k Fq)} (h : ∀ w, w ∈ S ↔ ∀ i, w i ≠ -1) (some : S.Nonempty) {w} (hw : ∀ i, w i = 0) :
    PMF.uniformOfFinset S some w = .ofReal ((8380416 : ℝ) ^ (k * 256))⁻¹ := by
  have c : Fintype.card Fq = 8380417 := (ZMod.card q).trans (by norm_num [q])
  have e : #S = 8380416 ^ (k * 256) := by rewrite [card_avoid _ _ S h, c]; rfl
  rw [PMF.uniformOfFinset_apply, if_pos ((h w).2 fun i => hw i ▸ zero_ne), e, ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_natCast, Nat.cast_pow,
    Nat.cast_ofNat]
theorem zero_odds : (2 : ℝ≥0∞) ^ 2000 * .ofReal ((8380416 : ℝ) ^ (8 * 256))⁻¹ < ENNReal.ofReal (1 / 2506700) ^ (8 * 256) := by
  have big : 2 ^ 2000 * 2506700 ^ (8 * 256) < 8380416 ^ (8 * 256) := by decide +kernel
  generalize 8 * 256 = n at *
  generalize 2000 = b at *
  have real : (2 : ℝ) ^ b * 2506700 ^ n < 8380416 ^ n := by exact_mod_cast big
  rw [← ENNReal.ofReal_pow (by norm_num), show (2 : ℝ≥0∞) = .ofReal 2 by simp, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_lt_ofReal_iff (by positivity), one_div, inv_pow, ← div_eq_mul_inv, ← one_div,
    div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  exact real
theorem le_given {β : Type} (p : PMF β) (test E : β → Prop) (h : ∀ x, E x → test x) :
    mean p (fun x => ind (E x)) ≤ mean (given p test) fun x => ind (E x) := by
  classical
  refine le_trans (mean_mono p fun x _ => ?_) ((mul_mean_given p test _).symm.le.trans (mul_le_of_le_one_left' ?_))
  · by_cases c : E x
    · rw [if_pos (h x c)]
    · rw [ind_neg c]; exact zero_le
  · exact (p.toOuterMeasure.mono (Set.subset_univ _)).trans_eq ((p.toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _))
theorem zero_likely {s : Fin (15 * 256) → ℝ} (hs : ∀ i, 3 ≤ s i ∧ s i ≤ 10 ^ 6) :
    ENNReal.ofReal (1 / 2506700) ^ (8 * 256) ≤ mean (Lattice.gaussMat (Lattice.diagP s) 0) fun y => ind (image 0 (parts y) = 0) := by
  have z (x : Pair) (hx : x.2 = 0) : image 0 x = 0 := by
    funext c; simp [Common.image, hx, modq_zero, Mat.app, ringMul]
  rw [Lattice.gaussMat_diagP (fun i => by linarith [(hs i).1])
    (p := (indep₂ (fun i => gauss ((parts s).1 i) 0) fun i => gauss ((parts s).2 i) 0).map (partsEquiv ℤ).symm)]
  · rw [mean_map]
    refine le_trans ?_ (mean_ind_mono (E := fun x : Pair => x.2 = 0) _ fun x _ hx => ?_)
    · rw [Gauss.mean_indep₂]
      simp only [mean_const, mean_ind_eq, each_apply]
      refine le_of_eq_of_le ?_ (prod_le_prod' (f := fun _ => ENNReal.ofReal (1 / 2506700)) fun i _ =>
        le_mass_zero (hs _).1 (by have := (hs ⟨7 * 256 + i, by omega⟩).2; simp only [parts]; linarith))
      rw [prod_const, card_univ, Fintype.card_fin]
    · rw [show parts ((partsEquiv ℤ).symm x) = x from (partsEquiv ℤ).apply_symm_apply x]; exact z x hx
  · intro y
    rw [map_equiv_apply, Equiv.symm_symm, Gauss.indep₂_apply, prod_split (show 7 * 256 + 8 * 256 = 15 * 256 by norm_num)]
    rfl
theorem smooth_needed : SmoothNeeded := by
  intro m P g s some hs hr hc
  have p0 (i) : 0 < s i := by linarith [(hs i).1]
  have hl : P.lift = 0 := by rw [Party.lift, hr, Matrix.zero_mul]
  have hn : noise P = diagonal fun i => s i ^ 2 := by rw [noise, hl, hc, Matrix.zero_mul, sub_zero]
  have big : 2 ^ 2000 * PMF.uniformOfFinset _ some 0 < ((nonceLaw (images 0) P g).map (images 0).image) 0 := by
    rewrite [unif_kept (mem_good 0) some fun i => Pi.zero_apply i]
    refine zero_odds.trans_le ((zero_likely hs).trans ?_)
    rw [← mean_ind_eq, mean_map, nonceLaw, hn, hl, inv_diag p0, Matrix.zero_mulVec]
    exact le_given _ (fun y => (images 0).image y ∈ (images 0).good) (fun y => (images 0).image y = 0)
      fun y hy => by rewrite [mem_good]; exact fun i => (congrFun hy i).trans_ne zero_ne
  have no (k) (hk : k ≤ 2 ^ 2000) : ¬ RatioLe k ((nonceLaw (images 0) P g).map (images 0).image) (.uniformOfFinset _ some) :=
    fun h => absurd ((h 0).trans (mul_le_mul_left hk _)) (not_le.2 big)
  have pd : (noise P).PosDef := hn ▸ PosDef.diagonal fun i => pow_pos (p0 i) 2
  refine ⟨big, no, pd, fun η hη h => no _ ?_ (imageFlat _ _ _ _ η P g some (by linarith) pd h).1⟩
  have e : smoothFactor η ≤ 3 := (div_le_iff₀ (by linarith)).2 (by linarith)
  refine (ENNReal.ofReal_le_ofReal e).trans ?_
  rw [ENNReal.ofReal_ofNat]
  exact le_trans (by norm_num : (3 : ℝ≥0∞) ≤ 2 ^ 2) (pow_le_pow_right₀ one_le_two (by norm_num))

end JointTest.Witness
