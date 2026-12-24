import LowerBounds.Copies.Statement.Rules
/-! # Proofs of the counting facts -/
namespace LowerBounds.Copies
open Finset Function

theorem marks : Marks := by
  intro n k m B U d a len χ hχ hr hm
  have h1 : ∀ x, ∑ r ∈ {r | x ∈ Ico (a r) (a r + len r)}, χ (d r) ≤ 1 := by
    intro x
    set I : Finset (Fin m) := {r | x ∈ Ico (a r) (a r + len r)}
    have hd : ∀ r ∈ I, ∀ r' ∈ I, r < r' → Disjoint (U r) (U r') := fun r h r' h' hlt => by_contra fun hc => by
      have := hm r r' hlt hc
      simp only [I, mem_filter, mem_Ico] at h h'
      omega
    have h2 : ∑ r ∈ I, #(U r) ≤ n + k := by
      rw [← card_biUnion]
      · simpa using card_le_univ (I.biUnion U)
      · intro r h r' h' hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact hd r h r' h' hlt
        · exact (hd r' h' r h hlt).symm
    have h3 : ∑ r ∈ I, d r + #I * k ≤ n + k := by
      refine le_trans (le_of_eq ?_) ((sum_le_sum fun r _ => (hr r).2.1).trans h2)
      simp [sum_add_distrib]
    have h4 : ∑ r ∈ I, d r ≤ n := by
      rcases I.eq_empty_or_nonempty with h | h
      · simp [h]
      · have := Nat.mul_le_mul_right k (card_pos.2 h); omega
    have := hχ (I.val.map d) (fun h => by
      obtain ⟨r, -, h⟩ := Multiset.mem_map.1 h
      have := (hr r).1; omega) h4
    rwa [Multiset.map_map] at this
  calc ∑ r, χ (d r) * len r = ∑ r, ∑ x ∈ range B, if x ∈ Ico (a r) (a r + len r) then χ (d r) else 0 := by
        refine sum_congr rfl fun r _ => ?_
        rw [sum_ite_mem, inter_eq_right.2 fun x hx => by have := (hr r).2.2; simp at hx ⊢; omega]
        simp [mul_comm]
    _ = ∑ x ∈ range B, ∑ r ∈ {r | x ∈ Ico (a r) (a r + len r)}, χ (d r) := by
        rw [sum_comm]; simp only [sum_filter]
    _ ≤ B := by simpa using sum_le_card_nsmul (range B) _ 1 fun x _ => h1 x

theorem windows : Windows := by
  intro n h X hn
  rcases Nat.eq_zero_or_pos h with rfl | h0
  · exact ⟨fun _ => ∅, by simp, by simp⟩
  have : NeZero n := ⟨by omega⟩
  let pt : ℕ → Fin h → Fin n := fun j e => Fin.ofNat n (j * h + e)
  refine ⟨fun j => univ.image (pt j), fun j => ?_, fun x => ?_⟩
  · rw [card_image_of_injective _ fun e e' he => ?_, card_univ, Fintype.card_fin]
    have h1 : e.val ≡ e'.val [MOD n] := Nat.ModEq.add_left_cancel' _ (congrArg Fin.val he)
    exact Fin.ext (h1.eq_of_lt_of_lt (by omega) (by omega))
  · have key : ∀ j : Fin (n * X / h), ∃ e : Fin h, x ∈ univ.image (pt j) → pt j e = x := fun j => by
      by_cases hx : x ∈ univ.image (pt j)
      · obtain ⟨e, -, he⟩ := mem_image.1 hx; exact ⟨e, fun _ => he⟩
      · exact ⟨⟨0, h0⟩, fun h => absurd h hx⟩
    choose e he using key
    refine le_trans (card_le_card_of_injOn (t := range X) (fun j => (j * h + e j) / n) (fun j _ => ?_)
      fun j hj j' hj' hq => ?_) (card_range X).le
    · have h1 : (j.val + 1) * h ≤ n * X := (Nat.le_div_iff_mul_le h0).1 j.isLt
      have := (e j).isLt
      simp only [coe_range, Set.mem_Iio]
      exact Nat.div_lt_of_lt_mul (by nlinarith)
    · have h1 := congrArg Fin.val ((he j (mem_filter.1 hj).2).trans (he j' (mem_filter.1 hj').2).symm)
      have h2 : j.val * h + e j = j'.val * h + e j' := by
        rw [← Nat.div_add_mod (j.val * h + e j) n, ← Nat.div_add_mod (j'.val * h + e j') n]
        exact congrArg₂ (fun a b => n * a + b) hq h1
      have h3 := congrArg (· / h) h2
      simp only [mul_comm _ h, Nat.mul_add_div h0, Nat.div_eq_of_lt (Fin.isLt _)] at h3
      exact Fin.ext h3

theorem pieces : Pieces := by
  intro N f m holders hC
  refine ⟨fun e he => ?_, fun T hT => ?_⟩
  · choose A hA hc using fun j => exists_subset_card_eq (s := holders j) (n := e + 1) (he j)
    refine ⟨univ.image A, card_image_le.trans (by simp), by simpa using hc, fun C h => ?_⟩
    obtain ⟨j, hj⟩ := hC C h
    exact ⟨A j, mem_image_of_mem _ (mem_univ j), (hA j).trans (subset_compl_iff_disjoint_left.2 hj)⟩
  · have h1 : ∀ j, #(holders j)ᶜ ≤ T - 1 := fun j => by
      by_contra hc
      obtain ⟨S, hS, hs⟩ := exists_subset_card_eq (s := (holders j)ᶜ) (n := T) (by omega)
      exact hT S hs j (disjoint_compl_left.mono_left hS)
    calc N.choose f = #(powersetCard f (univ : Finset (Fin N))) := by simp
      _ ≤ #(univ.biUnion fun j => powersetCard f (holders j)ᶜ) := card_le_card fun C h => by
          obtain ⟨j, hj⟩ := hC C (mem_powersetCard.1 h).2
          exact mem_biUnion.2 ⟨j, mem_univ _,
            mem_powersetCard.2 ⟨subset_compl_iff_disjoint_right.2 hj, (mem_powersetCard.1 h).2⟩⟩
      _ ≤ m * (T - 1).choose f := by
          refine (card_biUnion_le_card_mul univ _ ((T - 1).choose f) fun j _ => ?_).trans (by simp)
          rw [card_powersetCard]; exact Nat.choose_le_choose f (h1 j)

theorem majority : Majority := by
  intro N f S hN
  rcases lt_or_ge N f with hf | hf
  · simp [Nat.choose_eq_zero_of_lt hf]
  set all := powersetCard f (univ : Finset (Fin N))
  have deg : ∀ C ∈ all, #{C' ∈ all | C'ᶜ ⊆ C} = f.choose (N - f) := fun C hC => by
    rw [← (mem_powersetCard.1 hC).2, ← card_powersetCard, (mem_powersetCard.1 hC).2]
    refine card_bij' (fun A _ => Aᶜ) (fun A _ => Aᶜ) (fun A hA => ?_) (fun A hA => ?_) (by simp) (by simp)
    · simp only [all, mem_filter, mem_powersetCard] at hA ⊢
      exact ⟨hA.2, by simp [card_compl, hA.1.2]⟩
    · simp only [all, mem_filter, mem_powersetCard, compl_compl] at hA ⊢
      exact ⟨⟨subset_univ _, by simp [card_compl, hA.2]; omega⟩, hA.1⟩
  have h1 : #{C ∈ all | ¬ #S ≤ 2 * #(C ∩ S)} * f.choose (N - f) ≤
      #{C ∈ all | #S ≤ 2 * #(C ∩ S)} * f.choose (N - f) := by
    refine card_mul_le_card_mul (fun C C' => C'ᶜ ⊆ C) (fun C hC => ?_) fun C' hC' => ?_
    · rw [← deg C (mem_filter.1 hC).1]
      refine card_le_card fun C' h => ?_
      simp only [bipartiteAbove, mem_filter] at hC h ⊢
      refine ⟨⟨h.1, ?_⟩, h.2⟩
      have h2 := card_sdiff_add_card_inter S C'
      have h3 : #(S \ C') ≤ #(C ∩ S) := card_le_card fun x hx =>
        mem_inter.2 ⟨h.2 (mem_compl.2 (mem_sdiff.1 hx).2), (mem_sdiff.1 hx).1⟩
      rw [inter_comm C']; omega
    · rw [← deg C' (mem_filter.1 hC').1]
      refine card_le_card fun C h => ?_
      simp only [bipartiteBelow, mem_filter] at h ⊢
      exact ⟨h.1.1, compl_le_iff_compl_le.1 h.2⟩
  have h2 := Nat.le_of_mul_le_mul_right h1 (Nat.choose_pos (by omega))
  have h3 := card_filter_add_card_filter_not (s := all) fun C => #S ≤ 2 * #(C ∩ S)
  have h4 : #all = N.choose f := by simp [all]
  omega
end LowerBounds.Copies
