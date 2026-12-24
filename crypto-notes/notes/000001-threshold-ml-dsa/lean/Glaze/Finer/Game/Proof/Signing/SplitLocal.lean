import Glaze.Finer.Game.Proof.Signing.SplitTails
import Glaze.Finer.Game.Proof.Premises.Sums
-- A copy of `Glaze.Game.Proof.Signing.SplitLocal` for cells of 11 bits and more signers.
/-! # The split of the second part: one centre -/
noncomputable section
namespace Glaze.Game.Signing.Apart
open Common hiding Vec
open Common.Gauss JointTest Classical Real Prem
open Finset hiding image pi
open scoped ENNReal

theorem mean_fst (σ : ℝ × ℝ) (u : RealPair) (j) (g : ℤ → ℝ≥0∞) : mean (around σ u) (fun y => g (y.1 j)) = mean (gauss σ.1 (u.1 j)) g := by
  simp only [around, mean_indep₂, mean_const]; exact mean_each_coord _ j g
theorem mean_snd (σ : ℝ × ℝ) (u : RealPair) (i) (g : ℤ → ℝ≥0∞) : mean (around σ u) (fun y => g (y.2 i)) = mean (gauss σ.2 (u.2 i)) g := by
  simp only [around, mean_indep₂, mean_const]; exact mean_each_coord _ i g
theorem mean_both (σ : ℝ × ℝ) (u : RealPair) (j) (φ : Common.Vec 6 ℤ → ℝ≥0∞) (g : ℤ → ℝ≥0∞) :
    mean (around σ u) (fun y => φ y.2 * g (y.1 j)) = mean (around σ u) (fun y => φ y.2) * mean (gauss σ.1 (u.1 j)) g := by
  simp only [around, mean_indep₂, mean_const, mean_mul_const, mean_mul]; rw [mean_each_coord _ j g]
theorem few_small {J : Finset (Fin (6 * 256))} (h : #J ≤ 1) : Few J :=
  ⟨h.trans (by norm_num), fun _ => (card_filter_le ..).trans (h.trans (by norm_num))⟩
theorem within_eq : ENNReal.ofReal (1 + 2⁻¹ ^ 14) = 1 + .ofReal (2⁻¹ ^ 14) := by
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]

theorem gather {p e E G D l ε : ℝ≥0∞} (hp : p ≠ ⊤) (he : e ≤ 1) (hl : l ≤ 1) (hE : E ≤ e + D) (hG : G ≤ (1 + ε) * p)
    (h : p * e ≤ (1 + ε) * (G + (1 + ε) * (p * (e * l)) + (1 + ε) * (p * D))) :
    p * (E * (1 - l)) ≤ G + p * (ε * (3 + 2 * ε) + (1 + (1 + ε) ^ 2) * D) := by
  have h1 : e * l ≤ 1 := mul_le_one' he hl
  have h2 : p * (e * (1 - l)) ≤ G + p * (ε * (3 + 2 * ε) + (1 + ε) ^ 2 * D) := by
    refine ENNReal.le_of_add_le_add_right (a := p * (e * l)) (ENNReal.mul_ne_top hp (ne_top_of_le_ne_top ENNReal.one_ne_top h1)) ?_
    rw [← mul_add, ← mul_add, tsub_add_cancel_of_le hl, mul_one]
    calc _ ≤ _ := h
      _ = G + ε * G + (2 + ε) * ε * (p * (e * l)) + (1 + ε) ^ 2 * (p * D) + p * (e * l) := by ring
      _ ≤ G + ε * ((1 + ε) * p) + (2 + ε) * ε * (p * 1) + (1 + ε) ^ 2 * (p * D) + p * (e * l) := by gcongr
      _ = _ := by ring
  calc _ ≤ p * ((e + D) * (1 - l)) := by gcongr
    _ = p * (e * (1 - l)) + p * (D * (1 - l)) := by ring
    _ ≤ G + p * (ε * (3 + 2 * ε) + (1 + ε) ^ 2 * D) + p * (D * 1) := by gcongr; exact tsub_le_self
    _ = _ := by ring

variable {A : Mat} {σ : ℝ × ℝ} {u : RealPair} {t : Common.Vec 6 Fq}
theorem image_le (hA : Pinned A) (h1 : 115000 ≤ σ.1) (h2 : 240 ≤ σ.2) (F : Pair → Prop) :
    mean (around σ u) (fun y => ind (image A y = t) * ind (F y)) ≤ (1 + .ofReal (2⁻¹ ^ 14)) * Common.unif _ t := by
  have := (hA σ u ∅ ∅ (fun _ => 1) t h1 h2 (by simp) (few_small (by simp)) fun _ _ _ _ => rfl).1
  rw [mean_const, mul_one, within_eq] at this
  exact (mean_mono _ fun y _ => mul_le_mul' le_rfl (ind_le_one _)).trans this

/-- The claim around an integer centre with few places near a cut, at the width 240. -/
theorem at_centre (hA : Pinned A) (s : ℝ) (hs : 115000 ≤ s) (v : Common.Vec 5 ℝ) (b m : Common.Vec 6 ℤ) (few : Few (near b m))
    {β : Type} (mark : Fin (6 * 256) → ℤ → β) (E : (Fin (6 * 256) → β) → Prop) (L : Fin (5 * 256) → ℤ → Prop)
    (hl : ∑ j, mean (gauss s (v j)) (fun x => ind (L j x)) ≤ 1) :
    Common.unif _ t * (mean (around (s, 240) (v, fun i => m i)) (fun y => ind (E fun i => mark i (y.2 i))) *
        (1 - ∑ j, mean (gauss s (v j)) fun x => ind (L j x))) ≤
      mean (around (s, 240) (v, fun i => m i)) (fun y => ind (image A y = t) * ind ((E fun i => mark i (y.2 i)) ∧ ∀ j, ¬ L j (y.1 j))) +
        Common.unif _ t * (.ofReal (2⁻¹ ^ 14) * (3 + 2 * .ofReal (2⁻¹ ^ 14)) + (1 + (1 + .ofReal (2⁻¹ ^ 14)) ^ 2) *
          ∑ i, mean (gauss 240 (m i)) fun y => ind (Moves (mark i) (b i) (m i) y)) := by
  let N := around (s, 240) (v, fun i => m i)
  let F (y : Common.Vec 6 ℤ) : Prop := E fun i => mark i (if i ∈ near b m then y i else m i)
  have same (y : Common.Vec 6 ℤ) (h : ¬ ∃ i ∈ univ, Moves (mark i) (b i) (m i) (y i)) : F y ↔ E fun i => mark i (y i) := by
    refine iff_of_eq (congrArg E (funext fun i => ?_))
    split_ifs with hi
    · rfl
    · by_contra hc; exact h ⟨i, mem_univ _, fun k => hi (mem_filter.2 ⟨mem_univ _, k⟩), fun k => hc k.symm⟩
  have keep {y y' : Common.Vec 6 ℤ} (h : ∀ i ∈ near b m, y i = y' i) : F y = F y' :=
    congrArg E (funext fun i => by split_ifs with hi; exacts [congrArg _ (h i hi), rfl])
  have pin := fun K J Φ => hA (s, 240) (v, fun i => m i) K J Φ t hs le_rfl
  rw [within_eq] at pin
  have moved (i) := mean_snd (s, 240) (v, fun i => m i) i fun y => ind (Moves (mark i) (b i) (m i) y)
  refine gather (e := mean N fun y => ind (F y.2)) (PMF.apply_ne_top _ _) (mean_ind_le_one ..) hl ?_ (image_le hA hs le_rfl _) ?_
  · refine (mean_le_add_bad N (B := fun y => ∃ i ∈ univ, Moves (mark i) (b i) (m i) (y.2 i)) (g' := fun y => ind (F y.2)) (fun _ => ind_le_one _)
      fun y _ k => ind_mono (same _ k).2).trans ?_
    gcongr
    exact (mean_ind_exists_le univ N fun i y => Moves (mark i) (b i) (m i) (y.2 i)).trans (sum_le_sum fun i _ => (moved i).le)
  · refine (pin ∅ _ (fun y => ind (F y.2)) (by simp) few fun y y' _ h => by rw [keep h]).2.trans (mul_le_mul' le_rfl ?_)
    calc _ ≤ mean N fun y => ind (image A y = t) * ind ((E fun i => mark i (y.2 i)) ∧ ∀ j, ¬ L j (y.1 j)) +
            ∑ j, ind (image A y = t) * (ind (F y.2) * ind (L j (y.1 j))) + ∑ i, ind (image A y = t) * ind (Moves (mark i) (b i) (m i) (y.2 i)) := by
          refine mean_mono _ fun y _ => ?_
          simp only [← ind_and (F y.2), ← mul_sum, ← mul_add]
          refine mul_le_mul' le_rfl ((ind_mono (p' := (((E fun i => mark i (y.2 i)) ∧ ∀ j, ¬ L j (y.1 j)) ∨ ∃ j ∈ univ, F y.2 ∧ L j (y.1 j)) ∨
            ∃ i ∈ univ, Moves (mark i) (b i) (m i) (y.2 i)) fun h => ?_).trans ((ind_or_le ..).trans
              (add_le_add ((ind_or_le ..).trans (add_le_add le_rfl (ind_exists_mem_le ..))) (ind_exists_mem_le ..))))
          exact or_iff_not_imp_right.2 fun k => or_iff_not_imp_right.2 fun k' => ⟨(same _ k).1 h, fun j hj => k' ⟨j, mem_univ _, h, hj⟩⟩
      _ ≤ _ := by
          rw [mean_add, mean_add, mean_sum, mean_sum]
          simp only [mul_sum]
          refine add_le_add (add_le_add le_rfl (sum_le_sum fun j _ => ?_)) (sum_le_sum fun i _ => ?_)
          · refine (pin {j} _ (fun y => ind (F y.2) * ind (L j (y.1 j))) (by simp) few fun y y' h h' => ?_).1.trans_eq ?_
            · rw [keep h', h j (mem_singleton_self j)]
            · rw [mean_both _ _ j (fun y => ind (F y)) fun x => ind (L j x)]
          · refine (pin ∅ {i} (fun y => ind (Moves (mark i) (b i) (m i) (y.2 i))) (by simp) (few_small (by simp)) fun y y' _ h => ?_).1.trans_eq ?_
            · rw [h i (mem_singleton_self i)]
            · rw [moved]

end Glaze.Game.Signing.Apart
