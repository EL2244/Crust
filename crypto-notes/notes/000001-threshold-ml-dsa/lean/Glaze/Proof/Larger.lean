import Glaze.Statement.Larger
import RimeWider.Proof.Rests

/-! # Rests of a larger set: the even split is a split, and the sum over honest signers regroups by piece -/
noncomputable section
namespace Glaze.Proof
open Finset RimeWider Glaze

variable {N T : ℕ}

lemma one_le_card_sdiff {S : Finset (Fin N)} (hT : 1 ≤ T) (hS : T ≤ S.card) (U : PieceSet N T) :
    S.card - T + 1 ≤ (S \ U.1).card := by
  have := le_card_sdiff U.1 S
  have := U.2
  omega

lemma card_sdiff_le_holders (hT : 1 ≤ T) (S : Finset (Fin N)) (hS : T ≤ S.card) (U : PieceSet N T) :
    (S \ U.1).card ≤ N - T + 1 := by
  have h1 : (S \ U.1).card ≤ (univ \ U.1).card := card_le_card (sdiff_subset_sdiff (subset_univ _) subset_rfl)
  have h2 : (univ \ U.1).card = N - (T - 1) := by rw [card_univ_diff, Fintype.card_fin, U.2]
  have h3 : S.card ≤ N := by simpa using card_le_univ S
  omega

theorem largerRests : LargerRests := by
  intro N T K M E _ _ _ S C cut hT hS hK
  have hne : ∀ U : PieceSet N T, ((S \ U.1).card : K) ≠ 0 := fun U =>
    hK _ (le_trans (by omega) (one_le_card_sdiff hT hS U)) (card_sdiff_le_holders hT S hS U)
  have hsplit : Splits S (evenPart (T := T) (M := M) K S) := by
    intro U x
    simp only [evenPart, sum_const]
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul, mul_inv_cancel₀ (hne U), one_smul]
  have hsub : ∀ U : PieceSet N T, C.1 ⊆ U.1 ↔ U = C := fun U =>
    ⟨fun h => Subtype.ext (eq_of_subset_of_card_le h (by rw [U.2, C.2])).symm, fun h => h ▸ subset_rfl⟩
  refine ⟨hsplit, fun s e => ?_, fun U hU => ?_, one_le_card_sdiff hT hS C, card_sdiff_le_holders hT S hS C, ?_⟩
  · rw [RimeWider.Proof.sum_rests _ cut S C.1 hsplit s e]
    simp only [hsub]
    rw [filter_eq', if_pos (mem_univ _), sum_singleton, offset, add_sub_assoc]
    congr 2
    rw [sum_subtype (p := fun U : PieceSet N T => U ≠ C) _ (by simp)]
    refine sum_congr rfl fun U _ => ?_
    simp only [evenPart, sum_const]
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul, div_eq_mul_inv]
  · by_contra h
    push Not at h
    exact hU ((hsub U).1 h)
  · exact (card_le_card inter_subset_right).trans C.2.le

end Glaze.Proof
