import MoulinMajority.Sealed.Identify.Proof.Clash
import MoulinMajority.Sealed.Proof.Top
import MoulinMajority.Proof.Selection.All
/-! # The claims from the steps -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold
open Shared.Games Moulin.Proof
set_option exponentiation.threshold 6000
variable {G : Setup}

theorem rare_of (cl : Clashes) (lined : LinedBelow) (carry : Carries) {bad : (G : Setup) → RunSummary G → Prop}
    (h : ∀ G : Setup, G.Ok → ∀ y, Fine y → ¬ bad G y) : Rare bad := fun G V D dec B n n₀ M₀ S₀ M v hG room reads told gr hv hM => by
  intro c
  have u := cl G V D dec B n M c v (bad G) hG reads told gr hv hM (Nat.le_add_left ..) (h G hG)
  have w := carry lined G V _ D (B.joined dec n) n₀ M₀ S₀ M v hG room told gr hv hM
  have p (μ : ℝ) (m : 0 ≤ μ) : 0 ≤ v.collide 1 c μ := (gr.2.2 c c μ le_rfl m).2
  have e₁ (μ : ℝ) (m : 0 ≤ μ) := gr.1 c c μ μ le_rfl m le_rfl; have e₂ (μ : ℝ) (m : 0 ≤ μ) := gr.2.1 c c M μ le_rfl m
  have p₁ := p (1 / 2 ^ 384) (by positivity); have p₂ := p (1 / 2 ^ 512) (by positivity)
  have m₀ : (0 : ℝ) ≤ secrets G M / 2 ^ 512 := div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  have m₁ : (0 : ℝ) ≤ 1 / 2 ^ 384 := div_nonneg zero_le_one (pow_nonneg zero_le_two _)
  have six : (0 : ℝ) ≤ 6 := by norm_num
  have x₀ : 0 ≤ rootTerm v G c M := add_nonneg (add_nonneg (mul_nonneg six (e₁ _ m₀).2.2.1) (e₂ _ m₁).2.2.1) (e₁ _ m₁).2.2.1
  have q (a : ℝ) (k : ℕ) (h : 0 ≤ a) : 0 ≤ a / 2 ^ k := div_nonneg h (pow_nonneg zero_le_two _)
  have a₀ : 0 ≤ blameError G + addedTerm v G c M :=
    add_nonneg (add_nonneg (mul_nonneg zero_le_two (q _ _ (Nat.cast_nonneg _))) (q _ _ (Nat.cast_nonneg _)))
      (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg six (e₁ _ m₀).2.2.2) (e₂ _ m₁).2.2.2) (e₁ _ m₁).2.2.2)
        (q _ _ (mul_nonneg six (sq_nonneg _)))) p₂) (q _ _ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
  exact near_up (near_next (near_le u) w (add_nonneg p₁ p₂) x₀ a₀) (by rw [zero_add]) (le_of_eq (by ring))
theorem names_of (cl : Clashes) (lined : LinedBelow) (carry : Carries) : NoHonestBlamed := rare_of cl lined carry fun G ok ⟨key, p, l, missed⟩ ⟨_, lived, h⟩ => by
  obtain ⟨h1, h2⟩ := sure G key.committee G.corrupt _ p ok (by rw [inter_comm]; exact (ok.2 _).2.1)
    (lived.life .start fun x hx => (h x hx).2.grow (subset_univ _))
  rintro (⟨i, hi, e⟩ | ⟨e, he, d⟩ | ⟨y, hy, e⟩)
  exacts [e (h1 i hi), h2 e he d, e (h y hy).2]
theorem lasts_of (cl : Clashes) (lined : LinedBelow) (carry : Carries) : FailedSetsBounded := rare_of cl lined carry fun G ok ⟨key, p, l, missed⟩ ⟨ne, lived, h⟩ => by
  rintro ⟨few, bad⟩
  have big : G.threshold key.committee ≤ #(G.members key.committee) := ((ok.2 key.committee).2.2.resolve_left ne.ne_empty).2.1
  obtain ⟨-, h1, h2⟩ := bounded G key.committee (G.corrupt ∩ G.members key.committee) ((G.corrupt ∪ missed) ∩ G.members key.committee) _ p ok ne
    (inter_subset_inter subset_union_left (Subset.refl _)) inter_subset_right (by rw [inter_comm]; exact (ok.2 _).2.1)
    (by omega) (lived.life .start fun x hx => (h x hx).2.on (h x hx).1)
  rcases bad with e | ⟨z, e⟩
  · rw [zero_add] at h2; exact absurd h2 (not_le.2 e)
  · have := h1 z; rw [e] at this; cases this
theorem gainsGrow : GainsGrow :=
  ⟨fun q => ⟨(mono_counted q).hide, (mono_counted q).fresh, fun n n' μ l m => ⟨(mono_counted q).collide n n' μ l m, collide_counted q n m⟩⟩,
    fun q d h => ⟨(mono_quantum q d h).hide, (mono_quantum q d h).fresh, fun n n' μ l m => ⟨(mono_quantum q d h).collide n n' μ l m, collide_quantum q d h n m⟩⟩⟩
end MoulinMajority.Sealed.Identify
