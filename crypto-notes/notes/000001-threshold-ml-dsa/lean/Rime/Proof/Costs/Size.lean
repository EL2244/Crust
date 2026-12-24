import Rime.Proof.Costs.Spec
open Common
noncomputable section
namespace Rime.Costs
open Classical Finset Shared.Games Rime.Keygen
theorem parts_length (G : Setting) : (pieceSets G).length ≤ G.n.choose (G.t - 1) := by
  have nd : (pieceSets G).Nodup := by
    refine List.Pairwise.filterMap _ (fun m m' h C hC C' hC' e => ?_)
      (List.Pairwise.and_mem.1 (List.nodup_range (n := 2 ^ G.n)))
    obtain ⟨a, b, c⟩ := h
    dsimp only at hC hC'
    split_ifs at hC hC'
    cases hC; cases hC'
    refine c (Nat.eq_of_testBit_eq fun k => ?_)
    by_cases l : k < G.n
    · have := congrArg (fun s : PieceSet G => (⟨k, l⟩ : Party G) ∈ s.1) e
      simpa using this
    · have p := Nat.pow_le_pow_right (n := 2) (by norm_num) (not_lt.1 l)
      rw [Nat.testBit_lt_two_pow ((List.mem_range.1 a).trans_le p), Nat.testBit_lt_two_pow ((List.mem_range.1 b).trans_le p)]
  refine nd.length_le_card.trans (le_of_eq ?_)
  rw [Fintype.card_subtype, ← powerset_univ, ← powersetCard_eq_filter, card_powersetCard, card_univ, Fintype.card_fin]
theorem keyed_le (G : Setting) (h : G.n + G.n.choose (G.t - 1) ≤ 15) : keyed G ≤ 200 * 16 ^ 2 * 200 := by
  have w : G.width ≤ 15 := by have := parts_length G; unfold Setting.width; omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) (by omega)
theorem sizes : Sizes := by
  have l : ∀ ℓ ∈ lines, ℓ.n + ℓ.n.choose (ℓ.t - 1) ≤ 15 ∧ ℓ.K ≤ 125 ∧ ℓ.n ≤ 5 := by decide
  have r : ∀ ρ ∈ allowed, ρ.n + ρ.n.choose (ρ.t - 1) ≤ 15 ∧ ρ.K ≤ 250 ∧ ρ.n ≤ 5 := by decide +kernel
  refine ⟨fun ℓ h W a b c => ?_, fun ρ h W a b c => ?_⟩
  · obtain ⟨x, y, z⟩ := l ℓ h
    have k := keyed_le (Open.setting ℓ W) x
    simp only [total, a, b, c, Sess.work]; constructor <;> omega
  · obtain ⟨x, y, z⟩ := r ρ h
    have k := keyed_le (Masked.setting ρ W) x
    have w : Share.work ρ ≤ 34 * 251 := Nat.mul_le_mul (by omega) (by omega)
    simp only [total, a, b, c]; omega
theorem needed : Needed := fun ρ W C' i l h => by
  refine ⟨⟨0, 0, 0, none, fun _ => some 0, some ⟨0, 0, 0, 0, fun _ => none⟩, fun _ => ⟨none, none⟩, [], fun _ => none, []⟩, fun e => ?_⟩
  simp only [Share.toSums, Share.host, Share.request, room, List.map_nil, List.countP_nil, h, decide_true, Bool.and_self, if_true] at e
  exact absurd (e 0 (by simp [unif])).1 (by simp)
end Rime.Costs
