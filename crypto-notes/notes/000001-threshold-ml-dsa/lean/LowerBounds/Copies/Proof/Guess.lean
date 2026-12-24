import Common.Tools.Mean
import LowerBounds.Copies.Statement.Guess
import LowerBounds.Copies.Proof.Rules
import LowerBounds.Copies.Proof.RobustTwin
/-! # Proofs: guessing the coalition -/
noncomputable section
namespace LowerBounds.Copies
open Classical Common Finset
open scoped ENNReal

namespace Batches
variable {N f : ℕ} {S : Type} {B : Batches N S} {κ : ℝ≥0∞}

/-- A batch that is not tied splits for some coalition. -/
theorem splits_of_untied (hf : f ≤ N) (hB : B.Twinned f κ) {s : S} (h : ¬ Tied f 1 (B.can s)) :
    ∃ C, #C = f ∧ ∃ E, B.Splits C s E := by
  simp only [Tied, not_forall, not_not] at h
  obtain ⟨E, hE, C₀, hC₀, hp⟩ := h
  obtain ⟨C, hsub, hC⟩ := exists_superset_card_eq hC₀ (by simpa using hf)
  have h01 : E 0 ∩ E 1 ⊆ C := (hp (show (0 : Fin 2) ≠ 1 by decide)).trans hsub
  refine ⟨C, hC, (E 0 \ C, E 1 \ C), fun x hx => by simpa using (mem_sdiff.1 hx).2,
    fun x hx => by simpa using (mem_sdiff.1 hx).2, ?_, hB.larger s _ _ (hE 0) (by simp),
    hB.larger s _ _ (hE 1) (by simp)⟩
  exact disjoint_left.2 fun x h0 h1 =>
    (mem_sdiff.1 h0).2 (h01 (mem_inter.2 ⟨(mem_sdiff.1 h0).1, (mem_sdiff.1 h1).1⟩))

theorem untied_le_one (B : Batches N S) (f : ℕ) : ∀ n s, B.untied f n s ≤ 1
  | 0, _ => zero_le_one
  | n + 1, s => by
    rw [untied]; split_ifs
    · exact Common.mean_le_one _ (untied_le_one B f n)
    · exact le_rfl

theorem le_static (hB : B.Twinned f κ) {C : Finset (Fin N)} (hC : #C = f) {s : S} (h : ∃ E, B.Splits C s E) (n : ℕ) :
    κ ≤ B.static C (n + 1) s := by
  rw [static, dif_pos h]; exact hB.twin C s _ hC h.choose_spec

theorem mul_untied_le (B : Batches N S) (κ : ℝ≥0∞) (f n : ℕ) (s : S) : κ * B.untied f n s ≤ κ :=
  mul_le_of_le_one_right' (B.untied_le_one f n s)

theorem sum_static (hf : f ≤ N) (hB : B.Twinned f κ) :
    ∀ n s, κ * B.untied f n s ≤ ∑ C ∈ powersetCard f univ, B.static C n s
  | 0, _ => by simp [untied]
  | n + 1, s => by
    by_cases h : ∃ C, #C = f ∧ ∃ E, B.Splits C s E
    · obtain ⟨C, hC, h⟩ := h
      exact (B.mul_untied_le κ f _ s).trans ((le_static hB hC h n).trans
        (single_le_sum (f := fun C => B.static C (n + 1) s) (fun _ _ => zero_le) (by simp [hC])))
    · have ht : Tied f 1 (B.can s) := by_contra fun hn => h (splits_of_untied hf hB hn)
      rw [untied, if_pos ht, ← Common.mean_mul, sum_congr rfl fun C hC => by
        rw [static, dif_neg fun h' => h ⟨C, (mem_powersetCard.1 hC).2, h'⟩], ← Common.mean_sum]
      exact Common.mean_mono _ fun s' _ => sum_static hf hB n s'

theorem le_adaptive (hf : f ≤ N) (hB : B.Twinned f κ) : ∀ n s, κ * B.untied f n s ≤ B.adaptive f n s
  | 0, _ => by simp [untied]
  | n + 1, s => by
    rw [adaptive]; split_ifs with h
    · exact (B.mul_untied_le κ f _ s).trans (le_static hB h.choose_spec.1 h.choose_spec.2 0)
    · have ht : Tied f 1 (B.can s) := by_contra fun hn => h (splits_of_untied hf hB hn)
      rw [untied, if_pos ht, ← Common.mean_mul]
      exact Common.mean_mono _ fun s' _ => le_adaptive hf hB n s'

/-- If all sets of `T` parties can finish and `2 T ≤ f + N`, then each coalition splits the batch. -/
theorem splits_of_all (hB : B.Twinned f κ) {T : ℕ} (hT : T ≤ N) (h2 : 2 * T ≤ f + N) {s : S}
    (hs : ∀ F, #F = T → F ∈ B.can s) {C : Finset (Fin N)} (hC : #C = f) : ∃ E, B.Splits C s E := by
  have big : ∀ F : Finset (Fin N), T ≤ #F → F ∈ B.can s := fun F hF => by
    obtain ⟨G, hG, hc⟩ := exists_subset_card_eq hF
    exact hB.larger s G F (hs G hc) hG
  have hN : #C ≤ N := by simpa using card_le_univ C
  have hc : #Cᶜ = N - f := by simp [card_compl, hC]
  obtain ⟨E, hE, e⟩ := exists_subset_card_eq (s := Cᶜ) (n := T - f) (by omega)
  have hd : Disjoint C E := disjoint_left.2 fun x hx hx' => by simpa [hx] using hE hx'
  refine ⟨(E, Cᶜ \ E), hE, sdiff_subset, disjoint_sdiff, big _ ?_, big _ ?_⟩
  · rw [card_union_of_disjoint hd]; omega
  · rw [card_union_of_disjoint (disjoint_left.2 fun x hx hx' => by simpa [hx] using (mem_sdiff.1 hx').1),
      card_sdiff_of_subset hE]
    omega
end Batches

theorem tieForced : TieForced := by
  intro N f n S B κ hf hB
  refine ⟨fun ε hε => ?_, ?_, fun T hT h2 hs C hC => ?_⟩
  · calc κ * mean B.start (B.untied f n) = mean B.start fun s => κ * B.untied f n s := (Common.mean_mul ..).symm
      _ ≤ mean B.start fun s => ∑ C ∈ powersetCard f univ, B.static C n s :=
          Common.mean_mono _ fun s _ => Batches.sum_static hf hB n s
      _ = ∑ C ∈ powersetCard f univ, mean B.start (B.static C n) := Common.mean_sum ..
      _ ≤ ∑ _C ∈ powersetCard f (univ : Finset (Fin N)), ε := sum_le_sum fun C hC => hε C (mem_powersetCard.1 hC).2
      _ = N.choose f * ε := by simp
  · rw [← Common.mean_mul]; exact Common.mean_mono _ fun s _ => Batches.le_adaptive hf hB n s
  · exact Common.le_mean _ fun s h => Batches.le_static hB hC (Batches.splits_of_all hB hT h2 (hs s h) hC) 0

theorem twinsGiveKey : TwinsGiveKey := by
  intro N f ℓ n S Ω K St In Out B net β quiet φ p δ worlds play larger short hw serves hp hδ
  refine ⟨larger, fun C s E hC ⟨h1, h2, hd, c1, c2⟩ => ?_⟩
  have apart : Disjoint (beside E.1 false) (beside E.2 true) := Set.disjoint_left.2 fun
    | .inl _, a, b => disjoint_left.1 hd a b
    | .inr _, a, b => Bool.false_ne_true (Eq.trans (Eq.symm a) b)
  have := twoSets _ _ _ _ _ _ _ n (net C s) _ _ _ _ quiet (.inr false) (.inr true) (φ C s) (short C s) apart rfl rfl
    (serves C s E.1 false hC h1 c1) (serves C s E.2 true hC h2 c2)
  rw [hw, tsub_le_iff_right]
  exact ((pow_le_pow_left' (hp C s) 2).trans this).trans (add_le_add_right (hδ C s E.1 E.2) _)

theorem majorityForced : MajorityForced := by
  intro N f Ω run ran forge hf hwin hsafe
  refine ⟨by_contra fun hN => ?_, fun F hF => by_contra fun hs => ?_⟩
  · set all := powersetCard f (univ : Finset (Fin N))
    have hne : all.Nonempty := powersetCard_nonempty.2 (by simpa using hf)
    have low : (N.choose f : ℝ≥0∞) ≤ 2 * ∑ C ∈ all, mean run (forge C) := by
      rw [← Common.mean_sum, ← Common.mean_mul]
      refine Common.le_mean _ fun ω _ => ?_
      have h1 : (N.choose f : ℝ≥0∞) ≤ 2 * (#{C ∈ all | #(ran ω) ≤ 2 * #(C ∩ ran ω)} : ℕ) := by
        exact_mod_cast majority N f (ran ω) (by omega)
      refine h1.trans (mul_le_mul_right ?_ 2)
      rw [card_eq_sum_ones, Nat.cast_sum]
      refine le_trans (sum_le_sum fun C hC => ?_) (sum_le_sum_of_subset (filter_subset _ all))
      simpa using hwin C ω (mem_powersetCard.1 (mem_filter.1 hC).1).2 (mem_filter.1 hC).2
    have high : ∑ C ∈ all, mean run (forge C) < ∑ _C ∈ all, (1 / 2 : ℝ≥0∞) :=
      ENNReal.sum_lt_sum_of_nonempty hne fun C hC => hsafe C (mem_powersetCard.1 hC).2
    have hc : 2 * ∑ _C ∈ all, (1 / 2 : ℝ≥0∞) = N.choose f := by
      simp only [sum_const, all, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_left_comm, one_div, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
    exact absurd (low.trans_lt ((ENNReal.mul_lt_mul_right (by simp) (by simp) high).trans_eq hc)) (lt_irrefl _)
  · obtain ⟨C, hC, hh⟩ : ∃ C : Finset (Fin N), #C = f ∧ #F ≤ 2 * #(C ∩ F) := by
      rcases le_total #F f with h | h
      · obtain ⟨C, hsub, hC⟩ := exists_superset_card_eq h (by simpa using hf)
        exact ⟨C, hC, by rw [inter_eq_right.2 hsub]; omega⟩
      · obtain ⟨C, hsub, hC⟩ := exists_subset_card_eq h
        exact ⟨C, hC, by rw [inter_eq_left.2 hsub]; omega⟩
    have : 1 ≤ mean run (forge C) := Common.le_mean _ fun ω hω => hwin C ω hC (by rwa [hF ω hω])
    exact absurd (this.trans_lt (hsafe C hC)) (by simp)
end LowerBounds.Copies
