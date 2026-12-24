import Aggregate.Outer.Statement.Fold

open Finset Polynomial

namespace Aggregate.Iop

theorem corradi {ι κ : Type*} [Fintype ι] [DecidableEq ι] (L : Finset κ) (S : κ → Finset ι) (A D : ℕ)
    (hA : ∀ i ∈ L, A ≤ (S i).card)
    (hD : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → (S i ∩ S j).card ≤ D) :
    (L.card : ℤ) * (A ^ 2 - Fintype.card ι * D) ≤ Fintype.card ι * (A - D) ∨ L = ∅ := by
  classical
  rcases L.eq_empty_or_nonempty with h | hne
  · exact Or.inr h
  left
  have : ∀ i, ∃ T : Finset ι, i ∈ L → T ⊆ S i ∧ T.card = A := fun i => by
    by_cases hi : i ∈ L
    · obtain ⟨T, h1, h2⟩ := exists_subset_card_eq (hA i hi)
      exact ⟨T, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose T hT using this
  let e : κ → ι → ℤ := fun i x => if x ∈ T i then 1 else 0
  have h1 : ∑ x, ∑ i ∈ L, e i x = L.card * A := by
    rw [sum_comm]
    have : ∀ i ∈ L, ∑ x, e i x = A := fun i hi => by
      simp [e, (hT i hi).2]
    rw [sum_congr rfl this]; simp
  have h2 : ∑ x, (∑ i ∈ L, e i x) ^ 2 ≤ L.card * (A + (L.card - 1) * D) := by
    have : ∑ x, (∑ i ∈ L, e i x) ^ 2 = ∑ i ∈ L, ∑ j ∈ L, ((T i ∩ T j).card : ℤ) := by
      simp only [sq, sum_mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      have : ∀ x, e i x * e j x = if x ∈ T i ∩ T j then 1 else 0 := fun x => by
        simp only [e, mem_inter]; split_ifs <;> simp_all
      simp only [this]
      rw [sum_boole, filter_mem_eq_inter, univ_inter]
    rw [this]
    have : ∀ i ∈ L, ∑ j ∈ L, ((T i ∩ T j).card : ℤ) ≤ A + (L.card - 1) * D := fun i hi => by
      rw [← add_sum_erase L _ hi, inter_self, (hT i hi).2]
      gcongr
      calc ∑ j ∈ L.erase i, ((T i ∩ T j).card : ℤ) ≤ ∑ _j ∈ L.erase i, (D : ℤ) := by
            refine sum_le_sum fun j hj => ?_
            have hj' := mem_erase.1 hj
            have := (card_le_card (inter_subset_inter (hT i hi).1 (hT j hj'.2).1)).trans
              (hD i hi j hj'.2 hj'.1.symm)
            exact_mod_cast this
        _ = (L.card - 1) * D := by
            rw [sum_const, card_erase_of_mem hi, nsmul_eq_mul, Nat.cast_sub (card_pos.2 hne)]; simp
    calc _ ≤ ∑ _i ∈ L, ((A : ℤ) + (L.card - 1) * D) := sum_le_sum this
      _ = _ := by simp
  have h3 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun x => ∑ i ∈ L, e i x)
  rw [h1, card_univ] at h3
  have hL : (0 : ℤ) < L.card := by exact_mod_cast card_pos.2 hne
  have hn : (0 : ℤ) ≤ Fintype.card ι := by positivity
  have h4 : (L.card * A : ℤ) ^ 2 ≤ Fintype.card ι * (L.card * (A + (L.card - 1) * D)) :=
    h3.trans (mul_le_mul_of_nonneg_left h2 hn)
  have h5 : (L.card : ℤ) * (L.card * A ^ 2) ≤ L.card * (Fintype.card ι * (A + (L.card - 1) * D)) := by
    nlinarith
  have h6 := le_of_mul_le_mul_left h5 hL
  nlinarith

theorem card_agree_le {F ι : Type*} [Field F] (ω : ι → F) (hω : Function.Injective ω) (D : ℕ)
    (p p' : F[X]) (hp : p.natDegree ≤ D) (hp' : p'.natDegree ≤ D) (hne : p ≠ p')
    (T : Finset ι) (hT : ∀ x ∈ T, p.eval (ω x) = p'.eval (ω x)) : T.card ≤ D := by
  classical
  by_contra h
  apply hne
  refine eq_of_natDegree_lt_card_of_eval_eq' p p' (T.image ω) ?_ ?_
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact hT x hx
  · rw [card_image_of_injective _ hω]; omega

theorem list_size {F ι W : Type*} [Field F] [Fintype ι] (ω : ι → F) (hω : Function.Injective ω)
    (D A : ℕ) (hJ : Fintype.card ι * D < A ^ 2) (f : ι → W → F) (L : Finset (W → F[X]))
    (hdeg : ∀ c ∈ L, ∀ w, (c w).natDegree ≤ D)
    (hagree : ∀ c ∈ L, ∃ S : Finset ι, A ≤ S.card ∧ ∀ x ∈ S, ∀ w, (c w).eval (ω x) = f x w) :
    L.card ≤ Fintype.card ι * (A - D) / (A ^ 2 - Fintype.card ι * D) := by
  classical
  have : ∀ c, ∃ S : Finset ι, c ∈ L → A ≤ S.card ∧ ∀ x ∈ S, ∀ w, (c w).eval (ω x) = f x w := fun c => by
    by_cases hc : c ∈ L
    · obtain ⟨S, h⟩ := hagree c hc; exact ⟨S, fun _ => h⟩
    · exact ⟨∅, fun h => absurd h hc⟩
  choose S hS using this
  have h := corradi L S A D (fun c hc => (hS c hc).1) (fun c hc c' hc' hne => by
    obtain ⟨w, hw⟩ := Function.ne_iff.1 hne
    refine card_agree_le ω hω D _ _ (hdeg c hc w) (hdeg c' hc' w) hw _ fun x hx => ?_
    rw [(hS c hc).2 x (mem_inter.1 hx).1 w, (hS c' hc').2 x (mem_inter.1 hx).2 w])
  rcases h with h | h
  · rw [Nat.le_div_iff_mul_le (by omega)]
    rcases le_total D A with hDA | hDA
    · zify [hJ.le, hDA]; exact h
    · have h0 : (Fintype.card ι : ℤ) * (A - D) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
      zify [hJ.le]
      exact (h.trans h0).trans (by positivity)
  · simp [h]

theorem encard_le_of_finsets {α : Type*} (s : Set α) (B : ℕ)
    (h : ∀ L : Finset α, (↑L : Set α) ⊆ s → L.card ≤ B) : s.encard ≤ B := by
  have hs : s.Finite := by
    by_contra hinf
    obtain ⟨t, hts, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (B + 1)
    have := h t hts
    omega
  rw [hs.encard_eq_coe_toFinset_card]
  exact_mod_cast h hs.toFinset (by simp)

theorem fold_list : FoldListStmt := by
  intro E _ N n D A a xs w hxs hJ ha
  classical
  apply encard_le_of_finsets
  intro L hL
  have hJ' : Fintype.card (Fin N) * D < (A - 1) ^ 2 := by simpa using hJ
  have key := list_size (ι := Fin N) (W := Fin n) xs hxs D (A - 1) hJ' (fun x t => w t x) L
    (fun c hc t => (hL hc).1 t)
    (fun c hc => by
      refine ⟨Finset.univ.filter fun x => ∀ t, (c t).eval (xs x) = w t x, ?_, ?_⟩
      · have h2 : a ≤ Set.ncard {x | ∀ t, (c t).eval (xs x) = w t x} := (hL hc).2
        have h3 : Set.ncard {x | ∀ t, (c t).eval (xs x) = w t x} =
            (Finset.univ.filter fun x => ∀ t, (c t).eval (xs x) = w t x).card := by
          rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
        omega
      · intro x hx t
        exact (Finset.mem_filter.1 hx).2 t)
  simpa [listBound] using key

end Aggregate.Iop
