import Rime.Mldsa87.Masked.Proof.Costs.Spec
import Rime.Mldsa87.Proof.Costs.KeyBase
open Common
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Costs
open Classical Finset Shared.Games Shared.GamesRime Rime.Mldsa87.Keygen Rime.Mldsa87.Costs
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
theorem keyWork_le (G : Setting) (h : G.n + G.n.choose (G.t - 1) ≤ 78) : keyWork G ≤ 200 * 79 ^ 2 * 704 := by
  have w : G.width ≤ 78 := by have := parts_length G; unfold Setting.width; omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) (by omega)
theorem sizes : Sizes := by
  have r : ∀ ρ ∈ allowed, ρ.n + ρ.n.choose (ρ.t - 1) ≤ 78 ∧ ρ.K ≤ 240 ∧ Share.work ρ ≤ 9640 := by decide +kernel
  intro ρ h W a b c
  obtain ⟨x, y, z⟩ := r ρ h
  have k := keyWork_le (Masked.setting ρ W) x
  have m := Nat.mul_le_mul_left (16 * 481 * 2 ^ 64) y
  have n := Nat.mul_le_mul_left (3 * 2 ^ 68) z
  simp only [total, a, b, c]
  nlinarith
theorem needed : Needed := fun ρ W C' i l h => by
  refine ⟨⟨0, 0, 0, none, fun _ => some 0, some ⟨0, 0, 0, 0, fun _ => none⟩, fun _ => ⟨none, none⟩, [], fun _ => none, []⟩, fun e => ?_⟩
  simp only [Share.toSums, Share.host, Share.request, room, List.map_nil, List.countP_nil, h, decide_true, Bool.and_self, if_true] at e
  exact absurd (e 0 (by simp [unif])).1 (by simp)
theorem under : Under := fun G b c h => by
  have := width_small (G := G)
  have u : (69 * G.width + 22) * width G ≤ keyWork G := Nat.mul_le_mul (by nlinarith [Nat.zero_le G.width]) (by omega)
  have v : 7 * width G ≤ keyWork G := Nat.mul_le_mul (by nlinarith [Nat.zero_le G.width]) (by omega)
  have := Nat.mul_le_mul_left b u; have := Nat.mul_le_mul_left c v; have := Nat.mul_le_mul_right (keyWork G) h
  simp only [single, Nat.add_mul] at *; omega
end Rime.Mldsa87.MaskedForm.Costs
