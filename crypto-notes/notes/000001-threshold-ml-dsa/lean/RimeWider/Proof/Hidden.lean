import RimeWider.Statement
/-! # What the corrupt parties miss on a ramp key

The honest parties, numbered in order, name each hidden piece by its honest holders: the complement of a hidden set is
a set of `N - T + 1` honest parties, and back. -/
noncomputable section
namespace RimeWider.Proof
open Finset RimeWider

variable {N T : ℕ}

/-- The honest parties in order. -/
def honestOrder (C : Finset (Fin N)) : Fin (N - C.card) ↪ Fin N :=
  (Cᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin])).toEmbedding

lemma honestOrder_not_mem (C : Finset (Fin N)) (i : Fin (N - C.card)) : honestOrder C i ∉ C := by
  have := Cᶜ.orderEmbOfFin_mem (by rw [card_compl, Fintype.card_fin]) i
  exact mem_compl.1 this

lemma honestOrder_onto (C : Finset (Fin N)) (x : Fin N) (hx : x ∉ C) : ∃ i, honestOrder C i = x := by
  have h := Cᶜ.range_orderEmbOfFin (by rw [card_compl, Fintype.card_fin])
  have : x ∈ Set.range (Cᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin])) := by
    rw [h]; simpa using hx
  obtain ⟨i, hi⟩ := this
  exact ⟨i, hi⟩

/-- The honest holders of a hidden piece, renumbered. -/
lemma map_holders (C : Finset (Fin N)) {U : Finset (Fin N)} (hCU : C ⊆ U) :
    (univ.filter (fun i => honestOrder C i ∉ U)).map (honestOrder C) = univ \ U := by
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, mem_sdiff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hx
    obtain ⟨i, rfl⟩ := honestOrder_onto C x fun h => hx (hCU h)
    exact ⟨i, hx, rfl⟩

lemma holders_map (C : Finset (Fin N)) (V : Finset (Fin (N - C.card))) :
    univ.filter (fun i => honestOrder C i ∉ univ \ V.map (honestOrder C)) = V := by
  ext i
  simp

/-- The bridge from the key's pieces to the renumbered hidden pieces. -/
lemma bridge (C : Finset (Fin N)) (hT : T - 1 ≤ N) (s : Finset (Fin N) → ℝ) (K : Finset (Fin (N - C.card))) :
    ∑ U ∈ (hiddenSets N T C).filter (fun U => Disjoint U (K.map (honestOrder C))), s U =
      heldBy (n := N - C.card) (g := N - (T - 1)) (fun V => s (univ \ V.1.map (honestOrder C))) K := by
  set e := honestOrder C
  unfold heldBy
  have hcard : ∀ U ∈ (hiddenSets N T C).filter (fun U => Disjoint U (K.map e)),
      (univ.filter (fun i => e i ∉ U)).card = N - (T - 1) := by
    intro U hU
    have hU' := mem_filter.1 (mem_filter.1 hU).1
    rw [← card_map e, map_holders C hU'.2, card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin,
      (mem_powersetCard.1 hU'.1).2]
  refine sum_bij' (fun U hU => (⟨univ.filter (fun i => e i ∉ U), hcard U hU⟩ : Sets (N - C.card) (N - (T - 1))))
    (fun V _ => univ \ V.1.map e) ?_ ?_ ?_ ?_ ?_
  · intro U hU
    refine mem_filter.2 ⟨mem_univ _, fun k hk => ?_⟩
    have hdis := (mem_filter.1 hU).2
    simp only [mem_filter, mem_univ, true_and]
    intro hkU
    exact disjoint_left.1 hdis hkU (mem_map_of_mem e hk)
  · intro V hV
    have hKV := (mem_filter.1 hV).2
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_⟩, ?_⟩
    · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_map, V.2]
      omega
    · intro c hc
      simp only [mem_sdiff, mem_univ, true_and, mem_map]
      rintro ⟨i, _, hi⟩
      exact honestOrder_not_mem C i (hi ▸ hc)
    · exact disjoint_left.2 fun x hx hxK => (mem_sdiff.1 hx).2 (map_subset_map.2 hKV hxK)
  · intro U hU
    have hU' := mem_filter.1 (mem_filter.1 hU).1
    simp only
    rw [map_holders C hU'.2, Finset.sdiff_sdiff_eq_self (subset_univ U)]
  · intro V hV
    apply Subtype.ext
    exact holders_map C V.1
  · intro U hU
    have hU' := mem_filter.1 (mem_filter.1 hU).1
    simp only
    rw [map_holders C hU'.2, Finset.sdiff_sdiff_eq_self (subset_univ U)]

theorem rampHidden : RampHidden := by
  intro N T C hC hT
  have hb := bridge (T := T) C hT
  have hcount : (hiddenSets N T C).card = (N - C.card).choose (N - (T - 1)) := by
    have := hb (fun _ => 1) ∅
    simp only [map_empty, disjoint_empty_right, filter_true_of_mem (fun _ _ => trivial), sum_const, nsmul_eq_mul,
      mul_one] at this
    unfold heldBy at this
    simp only [empty_subset, filter_true_of_mem (fun _ _ => trivial), sum_const, nsmul_eq_mul, mul_one, card_univ,
      Fintype.card_finset_len, Fintype.card_fin] at this
    exact_mod_cast this
  refine ⟨⟨?_, ?_, ?_⟩, fun U hU => not_subset.1 hU, ?_, hcount, ?_, honestOrder C, honestOrder_not_mem C, hb,
    fun s K => ?_, fun s => ?_⟩
  · intro U hU
    have hU' := mem_filter.1 (mem_coe.1 hU)
    have hcard := (mem_powersetCard.1 hU'.1).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_⟩)
    · rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, hcard]
    · exact disjoint_of_subset_right hU'.2 sdiff_disjoint
  · intro U _ U' _ h
    have h' : Uᶜ = U'ᶜ := by simpa [compl_eq_univ_sdiff] using h
    exact compl_injective h'
  · intro V hV
    have hV' := mem_filter.1 (mem_coe.1 hV)
    have hcard := (mem_powersetCard.1 hV'.1).2
    refine ⟨univ \ V, mem_coe.2 (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_⟩), ?_⟩
    · rw [card_sdiff_of_subset (subset_univ V), card_univ, Fintype.card_fin, hcard]
      omega
    · exact subset_sdiff.2 ⟨subset_univ _, hV'.2.symm⟩
    · exact Finset.sdiff_sdiff_eq_self (subset_univ V)
  · intro K hK U hU hKU
    have hCU := (mem_filter.1 hU).2
    exact hK (disjoint_of_subset_right hCU (subset_sdiff.1 hKU).2)
  · rw [hcount]
    exact Nat.choose_pos (by omega)
  · rw [← hb s K]
    have hset : (hiddenSets N T C).filter (fun U => Disjoint U (K.map (honestOrder C))) =
        (univ.filter fun U : PieceSet N T => Disjoint U.1 (K.map (honestOrder C)) ∧ C ⊆ U.1).map
          (Function.Embedding.subtype _) := by
      ext U
      simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype, hiddenSets,
        mem_powersetCard, subset_univ]
      constructor
      · rintro ⟨⟨hU, hCU⟩, hd⟩
        exact ⟨⟨U, hU⟩, ⟨hd, hCU⟩, rfl⟩
      · rintro ⟨U', ⟨hd, hCU⟩, rfl⟩
        exact ⟨⟨U'.2, hCU⟩, hd⟩
    unfold held
    rw [hset, sum_map, ← sum_filter, filter_filter]
    rfl
  · have := hb s ∅
    simp only [map_empty, disjoint_empty_right, filter_true_of_mem (fun _ _ => trivial)] at this
    rw [this]
    unfold heldBy hiddenSum
    simp only [empty_subset, filter_true_of_mem (fun _ _ => trivial)]

end RimeWider.Proof
