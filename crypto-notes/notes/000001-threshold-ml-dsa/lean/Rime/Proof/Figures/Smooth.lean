import Rime.Proof.Figures.Bridge
import Rime.Proof.Figures.Plan
import Rime.Proof.Lemmas.Gaussian.HintEasyFlat
import Rime.Proof.Lemmas.Gaussian.HintGoodCases
import Rime.Proof.Lemmas.Gaussian.HintPeel
open Common Rime.Lemmas Rime.Lemmas.Binding Rime.Lemmas.GaussianHints
noncomputable section
namespace Rime.Constants
open Classical Finset Shared.Games Real
open scoped ENNReal
open Rime.Lemmas.Ring (Ix Vq Abar blk)
open Rime.Lemmas.Hybrids (wP DG nsq rho SR)
open Rime.Lemmas.GadgetBinding (piPMF piPMF_apply)
variable {α β : Type}

theorem eps_nonneg : 0 ≤ eps := by unfold eps; positivity
theorem eps_le_third : eps ≤ 1 / 3 := by
  unfold eps
  calc (2 : ℝ) ^ (-110 : ℤ) ≤ 2 ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    _ ≤ 1 / 3 := by norm_num
theorem ec_is_e1 : ec = Renyi.Resp.e1 eps := rfl

theorem fewBad : FewBad := by
  have h := Good.good65_1183
  have e : ENNReal.ofReal deltaA = 2⁻¹ ^ 219 := by
    rw [deltaA, zpow_neg, ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.inv_pow]
    rw [show (219 : ℤ) = (219 : ℕ) from rfl, zpow_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [FewBad, e]
  refine le_of_eq_of_le ?_ h
  rw [chance, PMF.toOuterMeasure_apply, prA, Ex]
  refine tsum_congr fun A => ?_
  by_cases g : Good A
  · rw [Set.indicator_of_notMem (by simpa using g), ind]
    exact ((congrArg _ (if_neg (not_not.2 g))).trans (mul_zero _)).symm
  · rw [Set.indicator_of_mem (by simpa using g), ind]
    exact ((congrArg _ (if_pos g)).trans (mul_one _)).symm

theorem widths_le {h V : ℕ} (hh : 1 ≤ h) (hV : 1183 ^ 2 ≤ V) (i : Ix 6 5) :
    0 < blk 6 5 (√32 * 1183) 1183 i ∧ blk 6 5 (√32 * 1183) 1183 i ≤ blk 6 5 √(h * (32 * V) : ℝ) √(h * V : ℝ) i := by
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h2 : (1183 : ℝ) ^ 2 ≤ V := by exact_mod_cast hV
  cases i <;> simp only [Ring.blk_inl, Ring.blk_inr] <;> refine ⟨by positivity, le_sqrt_of_sq_le ?_⟩
  · rw [mul_pow, sq_sqrt (by norm_num)]; nlinarith
  · nlinarith

theorem within_of_flat {Ω Ω' X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] {P : PMF Ω} {φ : Ω → X} {ψ : Ω' → Y}
    {i : Ω → Ω'} (e : X ≃ Y) (h : ∀ x, e (φ x) = ψ (i x)) {c : ℝ≥0∞} (f : GaussianHints.Flat (P.map i) ψ c) :
    Within c (P.map φ) (unif X) := fun w => by
  have u : P.map φ w = (P.map i).map ψ (e w) := by
    rw [PMF.map_comp, ← map_inj_apply e.injective, PMF.map_comp, show e ∘ φ = ψ ∘ i from funext h]
  rw [u, PMF.uniformOfFintype_apply, Fintype.card_congr e]
  exact ⟨f.le_div _ _ _, f.inv_le _ _ _⟩
theorem flat : Flat := by
  intro A h V m hA hh hV
  obtain ⟨p₁, p₂⟩ := width_pos (h := h) (V := V) hh (lt_of_lt_of_le (by norm_num) hV)
  have f := flat_DG (abar A) _ _ (ix m) eps (Ring.Abar_surjective _) (widths_le hh hV) eps_nonneg
    (eps_le_third.trans_lt (by norm_num)) hA
  rw [← gaussAt_map p₁ p₂] at f
  exact within_of_flat vq.toEquiv (vq_image A) f

theorem map_le_map {p q : PMF α} {c : ℝ≥0∞} (h : ∀ x, p x ≤ c * q x) (f : α → β) (y : β) : p.map f y ≤ c * q.map f y := by
  rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  split_ifs
  · exact h x
  · exact zero_le
theorem uniform_single [DecidableEq α] (a : α) (h) : PMF.uniformOfFinset {a} h = PMF.pure a := by
  ext b; rw [PMF.uniformOfFinset_apply, PMF.pure_apply]; simp
theorem pi_pure {ι : Type} [Fintype ι] (a : ι → α) : piPMF (fun j => PMF.pure (a j)) = PMF.pure a := by
  ext b
  rw [piPMF_apply, PMF.pure_apply]
  split_ifs with e
  · subst e; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 e
    exact prod_eq_zero (mem_univ j) (by rw [PMF.pure_apply, if_neg hj])

theorem peel : Peel := by
  intro A V hA hV h hh m w x
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  have V0 : 0 < V := lt_of_lt_of_le (by norm_num) hV
  obtain ⟨p₁, p₂⟩ := width_pos (h := 1) (V := V) one_pos V0
  obtain ⟨q₁, q₂⟩ := width_pos (h := n + 1) (V := V) n.succ_pos V0
  have hV' : (2 : ℝ) * 1183 ^ 2 ≤ V := by exact_mod_cast hV
  let e := finSuccEquiv n
  have P := peel_holds (Ix 6 5) (Vq 6) (Fin n) (abar A) (blk 6 5 (√32 * 1183) 1183) (sig V) eps
    (fun j => -ix (m (e.symm j))) 0 (fun j => {vq (w (e.symm j))}) (fun _ => singleton_nonempty _)
    (Ring.Abar_surjective _) (fun i => by
      cases i <;> simp only [Ring.blk_inl, Ring.blk_inr] <;> refine ⟨by positivity, by assumption, ?_⟩
      · rw [mul_pow, sq_sqrt (by norm_num), sq_sqrt (by positivity)]; push_cast; linarith
      · rw [sq_sqrt (by positivity)]; push_cast; linarith) eps_nonneg (eps_le_third.trans_lt (by norm_num)) hA
  have P' := map_le_map (fun z => (P z).1) Prod.snd (ix x)
  rw [Fintype.card_fin] at P'
  refine le_of_eq_of_le ?_ (P'.trans_eq ?_)
  · have E : (each (n + 1) fun i => onCoset A (wide 1 V (m i)) (w i)).map (Equiv.arrowCongr e ix) =
        piPMF fun j => Hybrids.cond (DG (sig V) (-(-ix (m (e.symm j)))))
          fun r => abar A r - (0 : Option (Fin n) → Vq 6) j ∈ ({vq (w (e.symm j))} : Finset (Vq 6)) := by
      ext r
      rw [map_equiv_apply, each_apply, piPMF_apply, ← e.prod_comp]
      refine prod_congr rfl fun i _ => ?_
      simp only [neg_neg, Pi.zero_apply, sub_zero, mem_singleton, Equiv.symm_apply_apply]
      rw [← onCoset_map p₁ p₂, map_equiv_apply]; rfl
    rw [← E, PMF.map_comp, PMF.map_comp, ← map_inj_apply ix.injective, PMF.map_comp]
    refine congrArg (fun g => PMF.map g _ (ix x)) (funext fun r => ?_)
    simp only [Function.comp, ix_sum]
    rw [← e.sum_comp]; simp [e]
  · refine congrArg _ ?_
    simp only [uniform_single, pi_pure, PMF.pure_bind, PMF.map_comp]
    rw [← map_inj_apply ix.injective (onCoset A _ _), wide, onCoset_map q₁ q₂]
    have s : (fun i => √((n : ℝ) + 1) * sig V i) = blk 6 5 √((n + 1 : ℕ) * (32 * V) : ℝ) √((n + 1 : ℕ) * V : ℝ) := by
      funext i; cases i <;> simp only [Ring.blk_inl, Ring.blk_inr] <;> rw [← sqrt_mul (by positivity)] <;>
        push_cast <;> ring_nf
    have c : -∑ j, -ix (m (e.symm j)) = ix (∑ i, m i) := by rw [sum_neg_distrib, neg_neg, ix_sum, e.symm.sum_comp fun i => ix (m i)]
    have t : (fun r => abar A r - ∑ j, (0 : Option (Fin n) → Vq 6) j - ∑ j : Fin n, vq (w (e.symm (some j))) ∈
        ({vq (w (e.symm none))} : Finset (Vq 6))) = fun r => abar A r = vq (∑ i, w i) := by
      funext r
      have u : vq (∑ i, w i) = vq (w (e.symm none)) + ∑ j : Fin n, vq (w (e.symm (some j))) := by
        rw [map_sum, ← e.symm.sum_comp fun i => vq (w i), Fintype.sum_option]
      simp only [u, Pi.zero_apply, sum_const_zero, mem_singleton, sub_eq_iff_eq_add, add_zero]
    rw [s, c, t]
    exact congrArg (· (ix x)) (PMF.map_id _)

theorem image_scale (A : Mat) (c : Challenge) (s : Pair) :
    Common.image A (scale c s.1, scale c s.2) = scale c (Common.image A s) := by
  simp only [Common.image, modq_scale, app_scale, scale_add]
theorem scale_four (c : Challenge) (v : Vec 6 ℤ) (i) : scale c (fun i => 4 * v i) i = 4 * scale c v i := by
  simp only [scale, ringMul, mul_sum]; exact sum_congr rfl fun _ _ => by ring
theorem weight_moved (s₁ s₂ : ℝ) (c : Challenge) (s x : Pair) :
    weight s₁ s₂ (centre 1 c (scaled s)) x = weight s₁ s₂ 0 (x + (scale c s.1, scale c s.2)) := by
  refine congrArg (rho _) (funext fun i => ?_)
  cases i <;> simp only [ix_inl, ix_inr, centre, scaled, scale_four, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] <;> push_cast <;> ring

theorem moved : Moved := by
  intro A V c s w hV
  obtain ⟨p₁, p₂⟩ := width_pos (h := 1) (V := V) one_pos hV
  let v : Pair := (scale c s.1, scale c s.2)
  obtain ⟨e, h0, h1⟩ := onCoset_eq p₁ p₂ A 0 (w + scale c (Common.image A s))
  rw [wide, (onCoset_eq p₁ p₂ A _ w).1]
  change _ = PMF.map (Equiv.subRight v) _
  rw [wide, e]
  refine (eq_wP fun x => ((map_equiv_apply ..).trans (wP_apply h0 h1 _)).trans ((mul_comm ..).trans (congrArg _ ?_))).1.symm
  rw [weight_moved]
  have u : Common.image A (x + v) = w + scale c (Common.image A s) ↔ Common.image A x = w := by
    rw [image_add, image_scale, add_left_inj]
  simp only [Equiv.subRight_symm_apply, u, v]
  split_ifs <;> rfl

theorem rises : Rises := fun ω a M b b' h0 h1 ha hM hb hbb =>
  have g : 0 < 1 - ω ^ 2 := by nlinarith
  have M0 : 0 < M := by linarith
  ⟨Renyi.Resp.etaPlus_mono g M0 hb hbb, Renyi.Resp.gPlus_mono g M0 (by linarith) hb hbb,
    Renyi.Resp.etaPlus_nonneg hb.le M0.le _, Renyi.Resp.gPlus_nonneg g M0.le _ _ _⟩
end Rime.Constants
