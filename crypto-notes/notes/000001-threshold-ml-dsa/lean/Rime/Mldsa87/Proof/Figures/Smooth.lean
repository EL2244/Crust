import Rime.Mldsa87.Proof.Figures.Bridge
import Rime.Proof.Figures.Smooth
import Rime.Proof.Lemmas.Gaussian.HintEasyConvB
open Common Rime.Lemmas Rime.Lemmas.Binding Rime.Lemmas.GaussianHints Rime.Lemmas.Hints
noncomputable section
namespace Rime.Mldsa87.Constants
open Classical Finset Shared.Games Real
open scoped ENNReal
open Rime.Lemmas.Ring (Ix Vq Abar blk)
open Rime.Lemmas.Hybrids (wP DG nsq rho SR)
open Rime.Lemmas.GadgetBinding (piPMF piPMF_apply prodPMF)
open Rime.Lemmas.Renyi.Resp (e1)
open Rime.Constants (wP_apply eq_wP map_inj_apply map_equiv_apply within_of_flat map_le_map uniform_single pi_pure)

theorem chance_eq_prA (E : Mat → Prop) : chance (unif Mat) E = prA 8 7 E := by
  rw [chance, PMF.toOuterMeasure_apply, prA, Ex]
  refine tsum_congr fun A => ?_
  by_cases g : E A
  · rw [Set.indicator_of_mem (by simpa using g), ind]
    exact ((congrArg _ (if_pos g)).trans (mul_one _)).symm
  · rw [Set.indicator_of_notMem (by simpa using g), ind]
    exact ((congrArg _ (if_neg g)).trans (mul_zero _)).symm
theorem ofReal_two_zpow (n : ℕ) : ENNReal.ofReal (2 ^ (-(n : ℤ))) = 2⁻¹ ^ n := by
  rw [zpow_neg, ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.inv_pow, zpow_natCast,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
theorem few_bad : chance (unif Mat) (¬ Good ·) ≤ .ofReal (2 ^ (-290 : ℤ)) := by
  rw [chance_eq_prA]; exact Good.goodNum_holds.1.trans_eq (ofReal_two_zpow 290).symm

variable {s₁ s₂ ε u₁ u₂ : ℝ} {A : Mat}
theorem flat_ratio (hA : Smooth s₁ s₂ ε A) (h₁ : 0 < s₁) (h₂ : 0 < s₂) (e₀ : 0 ≤ ε) (e₁ : ε < 1) (l₁ : s₁ ^ 2 ≤ u₁)
    (l₂ : s₂ ^ 2 ≤ u₂) (m : RealPair) : Flat ((gaussAt √u₁ √u₂ m).map ix) (abar A) (.ofReal (e1 ε)) := by
  have p₁ := le_sqrt_of_sq_le l₁; have p₂ := le_sqrt_of_sq_le l₂
  rw [gaussAt_map (h₁.trans_le p₁) (h₂.trans_le p₂)]
  exact flat_DG (abar A) _ _ (ix m) ε (Ring.Abar_surjective _)
    (fun i => by cases i; exacts [⟨h₁, p₁⟩, ⟨h₂, p₂⟩]) e₀ e₁ hA
theorem flat (hA : Smooth s₁ s₂ ε A) (h₁ : 0 < s₁) (h₂ : 0 < s₂) (e₀ : 0 ≤ ε) (e₁ : ε < 1) (l₁ : s₁ ^ 2 ≤ u₁)
    (l₂ : s₂ ^ 2 ≤ u₂) (m : RealPair) : Within (.ofReal (e1 ε)) ((gaussAt √u₁ √u₂ m).map (image A)) (unif _) :=
  within_of_flat vq.toEquiv (vq_image A) (flat_ratio hA h₁ h₂ e₀ e₁ l₁ l₂ m)

theorem peel (hA : Smooth s₁ s₂ ε A) (h₁ : 0 < s₁) (h₂ : 0 < s₂) (e₀ : 0 ≤ ε) (e₁ : ε < 1) (l₁ : 2 * s₁ ^ 2 ≤ u₁)
    (l₂ : 2 * s₂ ^ 2 ≤ u₂) {h : ℕ} (hh : 1 ≤ h) (m : Fin h → RealPair) (w : Fin h → Vec 8 Fq) :
    Within (.ofReal (e1 ε) ^ h) ((each h fun i => onCoset A (gaussAt √u₁ √u₂ (m i)) (w i)).map fun r => ∑ i, r i)
      (onCoset A (gaussAt √(h * u₁) √(h * u₂) (∑ i, m i)) (∑ i, w i)) := by
  intro x
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  have v₁ : 0 < u₁ := by nlinarith [sq_pos_of_pos h₁]
  have v₂ : 0 < u₂ := by nlinarith [sq_pos_of_pos h₂]
  have p₁ := sqrt_pos.2 v₁; have p₂ := sqrt_pos.2 v₂
  have q₁ : 0 < √((n + 1 : ℕ) * u₁) := sqrt_pos.2 (by positivity)
  have q₂ : 0 < √((n + 1 : ℕ) * u₂) := sqrt_pos.2 (by positivity)
  let e := finSuccEquiv n
  have P := peel_holds (Ix 8 7) (Vq 8) (Fin n) (abar A) (blk 8 7 s₁ s₂) (blk 8 7 √u₁ √u₂) ε
    (fun j => -ix (m (e.symm j))) 0 (fun j => {vq (w (e.symm j))}) (fun _ => singleton_nonempty _)
    (Ring.Abar_surjective _) (fun i => by
      cases i <;> simp only [Ring.blk_inl, Ring.blk_inr] <;> refine ⟨by assumption, by assumption, ?_⟩
      · rw [sq_sqrt v₁.le]; linarith
      · rw [sq_sqrt v₂.le]; linarith) e₀ e₁ hA
  have P₁ := map_le_map (fun z => (P z).1) Prod.snd (ix x)
  have P₂ := map_le_map (fun z => (P z).2) Prod.snd (ix x)
  rw [Fintype.card_fin] at P₁ P₂
  refine (fun (E₁ : _ = _) (E₂ : _ = _) => ⟨E₁.trans_le (P₁.trans_eq (congrArg _ E₂)),
    E₂.symm.trans_le (P₂.trans_eq (congrArg _ E₁.symm))⟩) ?_ ?_
  · have E : (each (n + 1) fun i => onCoset A (gaussAt √u₁ √u₂ (m i)) (w i)).map (Equiv.arrowCongr e ix) =
        piPMF fun j => Hybrids.cond (DG (blk 8 7 √u₁ √u₂) (-(-ix (m (e.symm j)))))
          fun r => abar A r - (0 : Option (Fin n) → Vq 8) j ∈ ({vq (w (e.symm j))} : Finset (Vq 8)) := by
      ext r
      rw [map_equiv_apply, each_apply, piPMF_apply, ← e.prod_comp]
      refine prod_congr rfl fun i _ => ?_
      simp only [neg_neg, Pi.zero_apply, sub_zero, mem_singleton, Equiv.symm_apply_apply]
      rw [← onCoset_map p₁ p₂, map_equiv_apply]; rfl
    rw [← E, PMF.map_comp, PMF.map_comp, ← map_inj_apply ix.injective, PMF.map_comp]
    refine congrArg (fun g => PMF.map g _ (ix x)) (funext fun r => ?_)
    simp only [Function.comp, ix_sum]
    rw [← e.sum_comp]; simp [e]
  · simp only [uniform_single, pi_pure, PMF.pure_bind, PMF.map_comp]
    rw [← map_inj_apply ix.injective (onCoset A _ _), onCoset_map q₁ q₂]
    have s : (fun i => √((n : ℝ) + 1) * blk 8 7 √u₁ √u₂ i) = blk 8 7 √((n + 1 : ℕ) * u₁) √((n + 1 : ℕ) * u₂) := by
      funext i; cases i <;> simp only [Ring.blk_inl, Ring.blk_inr] <;> rw [← sqrt_mul (by positivity)] <;>
        push_cast <;> ring_nf
    have c : -∑ j, -ix (m (e.symm j)) = ix (∑ i, m i) := by rw [sum_neg_distrib, neg_neg, ix_sum, e.symm.sum_comp fun i => ix (m i)]
    have t : (fun r => abar A r - ∑ j, (0 : Option (Fin n) → Vq 8) j - ∑ j : Fin n, vq (w (e.symm (some j))) ∈
        ({vq (w (e.symm none))} : Finset (Vq 8))) = fun r => abar A r = vq (∑ i, w i) := by
      funext r
      have u : vq (∑ i, w i) = vq (w (e.symm none)) + ∑ j : Fin n, vq (w (e.symm (some j))) := by
        rw [map_sum, ← e.symm.sum_comp fun i => vq (w i), Fintype.sum_option]
      simp only [u, Pi.zero_apply, sum_const_zero, mem_singleton, sub_eq_iff_eq_add, add_zero]
    rw [s, c, t]
    exact congrArg (· (ix x)) (PMF.map_id _)

theorem six_le {u v : ℝ} (hu : 72 ≤ u) (hv : 72 ≤ v) : 6 ≤ √u * √v / √(√u ^ 2 + √v ^ 2) := by
  rw [sq_sqrt (by linarith), sq_sqrt (by linarith), ← sqrt_mul (by linarith), ← sqrt_div (by positivity)]
  exact le_sqrt_of_sq_le (by rw [le_div_iff₀ (by linarith)]; nlinarith)
theorem card_ix (i : Fintype (Ix 8 7)) : @Fintype.card _ i = 3840 := by
  rw [Subsingleton.elim i (instFintypeSum _ _), Fintype.card_sum, Fintype.card_prod, Fintype.card_prod]
  simp only [Fintype.card_fin]
theorem conv_factor {n : ℕ} (h : n = 3840) : (n : ℝ) * (4.01 * delta 6) ≤ 2 ^ (-990 : ℤ) := by
  have d : delta 6 ≤ (2 : ℝ) ^ (-(1020 : ℝ)) := by
    have := pi_gt_d4; have := log_two_lt_d9
    apply delta_le_rpow (by norm_num) <;> nlinarith
  have e : (2 : ℝ) ^ (-(1020 : ℝ)) = 2 ^ (-30 : ℤ) * 2 ^ (-990 : ℤ) := by
    rw [← zpow_add₀ two_ne_zero, ← rpow_intCast]; norm_num
  have p : (0 : ℝ) < 2 ^ (-990 : ℤ) := by positivity
  rw [e] at d; rw [h]
  generalize (2 : ℝ) ^ (-990 : ℤ) = y at d p ⊢
  norm_num at d ⊢; linarith
theorem conv_near {v₁ v₂ : ℝ} (a₁ : 72 ≤ u₁) (a₂ : 72 ≤ u₂) (b₁ : 72 ≤ v₁) (b₂ : 72 ≤ v₂) (m m' : RealPair) :
    Within (.ofReal (exp (2 ^ (-990 : ℤ)))) ((gaussAt √u₁ √u₂ m).bind fun x => (gaussAt √v₁ √v₂ m').map (x + ·))
      (gaussAt √(u₁ + v₁) √(u₂ + v₂) (m + m')) := by
  intro x
  have p : ∀ {u : ℝ}, 72 ≤ u → 0 < √u := fun h => sqrt_pos.2 (by linarith)
  have C := convB_holds (Ix 8 7) (blk 8 7 √u₁ √u₂) (blk 8 7 √v₁ √v₂) (ix m) (ix m') 6 (by norm_num)
    (fun i => by cases i; exacts [⟨p a₁, p b₁⟩, ⟨p a₂, p b₂⟩]) (fun i => by cases i; exacts [six_le a₁ b₁, six_le a₂ b₂]) (ix x)
  have s : (fun i => √(blk 8 7 √u₁ √u₂ i ^ 2 + blk 8 7 √v₁ √v₂ i ^ 2)) = blk 8 7 √(u₁ + v₁) √(u₂ + v₂) := by
    funext i; cases i <;> simp only [Ring.blk_inl, Ring.blk_inr] <;> rw [sq_sqrt (by linarith), sq_sqrt (by linarith)]
  have E : ((gaussAt √u₁ √u₂ m).bind fun x => (gaussAt √v₁ √v₂ m').map (x + ·)) x =
      ((prodPMF (DG (blk 8 7 √u₁ √u₂) (ix m)) (DG (blk 8 7 √v₁ √v₂) (ix m'))).map fun w => w.1 + w.2) (ix x) := by
    rw [← gaussAt_map (p a₁) (p a₂), ← gaussAt_map (p b₁) (p b₂), ← map_inj_apply ix.injective, prodPMF, PMF.map_bind,
      PMF.map_bind, PMF.bind_map]
    refine congrArg (fun f => PMF.bind _ f (ix x)) (funext fun y => ?_)
    simp only [Function.comp_apply, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun z => ix_add y z)
  have G : gaussAt √(u₁ + v₁) √(u₂ + v₂) (m + m') x = DG (blk 8 7 √(u₁ + v₁) √(u₂ + v₂)) (ix m + ix m') (ix x) := by
    rw [gaussAt_apply (p (by linarith)) (p (by linarith)), ix_add]
  rw [s] at C
  rw [E, G]
  have key : ∀ {c c' p r : ℝ≥0∞}, c' ≤ c → p ≤ c' * r ∧ r ≤ c' * p → p ≤ c * r ∧ r ≤ c * p := fun f h =>
    ⟨h.1.trans (mul_le_mul_left f _), h.2.trans (mul_le_mul_left f _)⟩
  rw [card_ix] at C
  exact key (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (conv_factor rfl))) C

theorem moved (A : Mat) {s₁ s₂ : ℝ} (m : RealPair) (v : Pair) (w : Vec 8 Fq) (p₁ : 0 < s₁) (p₂ : 0 < s₂) :
    onCoset A (gaussAt s₁ s₂ (fun i => m.1 i - v.1 i, fun i => m.2 i - v.2 i)) w =
      (onCoset A (gaussAt s₁ s₂ m) (w + image A v)).map (· - v) := by
  obtain ⟨e, h0, h1⟩ := onCoset_eq p₁ p₂ A m (w + image A v)
  rw [(onCoset_eq p₁ p₂ A _ w).1]
  change _ = PMF.map (Equiv.subRight v) _
  rw [e]
  refine (eq_wP fun x => ((map_equiv_apply ..).trans (wP_apply h0 h1 _)).trans ((mul_comm ..).trans (congrArg _ ?_))).1.symm
  have t : weight s₁ s₂ (fun i => m.1 i - v.1 i, fun i => m.2 i - v.2 i) x = weight s₁ s₂ m (x + v) := by
    refine congrArg (Hybrids.rho _) (funext fun i => ?_)
    cases i <;> simp only [ix_inl, ix_inr, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> push_cast <;> ring
  have u : image A (x + v) = w + image A v ↔ image A x = w := by rw [image_add, add_left_inj]
  simp only [Equiv.subRight_symm_apply, t, u]
end Rime.Mldsa87.Constants
