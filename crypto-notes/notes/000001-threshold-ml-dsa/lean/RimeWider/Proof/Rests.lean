import RimeWider.Statement
/-! # Lemmas 2 and 4: what the honest signers' rests sum to

Each piece is counted once for each honest signer that holds it. A piece whose set contains the corrupt set is held by
every signer of `S` that holds it at all, and all of them are honest, so its parts sum to the piece. -/
noncomputable section
namespace RimeWider.Proof
open Finset RimeWider

variable {N T : ℕ} {M E : Type} [AddCommGroup M]

/-- The honest signers' shares, regrouped by piece. -/
lemma sum_shares (part : PieceSet N T → M → Fin N → M) (s : PieceSet N T → M) (S C : Finset (Fin N)) :
    ∑ i ∈ S \ C, shareOf part s i = ∑ U : PieceSet N T, ∑ i ∈ (S \ C) \ U.1, part U (s U) i := by
  unfold shareOf
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  rw [sdiff_eq_filter (S \ C) U.1, sum_filter]

lemma sum_rests (part : PieceSet N T → M → Fin N → M) (cut : Fin N → E → M) (S C : Finset (Fin N))
    (hs : Splits S part) (s : PieceSet N T → M) (e : E) :
    ∑ i ∈ S \ C, rest part cut s e i =
      ∑ U ∈ univ.filter (fun U : PieceSet N T => C ⊆ U.1), s U +
      ∑ U ∈ univ.filter (fun U : PieceSet N T => ¬ C ⊆ U.1), ∑ i ∈ (S \ C) \ U.1, part U (s U) i -
      ∑ i ∈ S \ C, cut i e := by
  unfold rest
  rw [sum_sub_distrib, sum_shares, ← sum_filter_add_sum_filter_not univ (fun U : PieceSet N T => C ⊆ U.1)]
  congr 2
  refine sum_congr rfl fun U hU => ?_
  have hCU := (mem_filter.1 hU).2
  have hsd : (S \ C) \ U.1 = S \ U.1 := by
    ext i
    simp only [mem_sdiff]
    constructor
    · rintro ⟨⟨hi, -⟩, hiU⟩
      exact ⟨hi, hiU⟩
    · rintro ⟨hi, hiU⟩
      exact ⟨⟨hi, fun hiC => hiU (hCU hiC)⟩, hiU⟩
  rw [hsd, hs U (s U)]

theorem rests : Rests := by
  intro N T M E _ S C part cut hs
  refine ⟨sum_rests part cut S C hs, fun s s' e h => ?_, ?_, fun hC => ?_⟩
  · rw [sum_rests part cut S C hs s e, sum_rests part cut S C hs s' e]
    have : ∑ U ∈ univ.filter (fun U : PieceSet N T => ¬ C ⊆ U.1), ∑ i ∈ (S \ C) \ U.1, part U (s U) i =
        ∑ U ∈ univ.filter (fun U : PieceSet N T => ¬ C ⊆ U.1), ∑ i ∈ (S \ C) \ U.1, part U (s' U) i :=
      sum_congr rfl fun U hU => by rw [h U (mem_filter.1 hU).2]
    rw [this]
    abel
  · ext U
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype, hiddenSets, mem_powersetCard,
      subset_univ]
    constructor
    · rintro ⟨U', hC, rfl⟩
      exact ⟨U'.2, hC⟩
    · rintro ⟨hU, hC⟩
      exact ⟨⟨U, hU⟩, hC, rfl⟩
  · ext U
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hCU
      apply Subtype.ext
      exact (eq_of_subset_of_card_le hCU (by rw [U.2, hC])).symm
    · rintro rfl
      exact subset_refl _

end RimeWider.Proof
