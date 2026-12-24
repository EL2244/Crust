import Refine.QuorumLock.Statement
/-! # The search with its choices fixed is a run of the model -/
namespace Refine.QuorumLock
open Finset _root_.QuorumLock.Opening
open scoped Classical
variable {n : ℕ} {R : Fin n → Fin n → Prop} {T ρ : ℕ}

theorem least_none {p : Fin n → Prop} : least p = none ↔ ∀ u, ¬ p u := by simp [least]
theorem least_holds {p : Fin n → Prop} {u} (h : least p = some u) : p u := by simpa using List.find?_some h
theorem least_some {p : Fin n → Prop} {u} (h : p u) (h' : ∀ v < u, ¬ p v) : least p = some u := by
  refine List.find?_eq_some_iff_getElem.2 ⟨by simpa, u.val, by simp, by simp, fun j hj => ?_⟩
  simpa using h' ⟨j, by omega⟩ hj

theorem lowest_subset (W : Finset (Fin n)) : lowest T W ⊆ W := filter_subset _ _
theorem lowest_card (W : Finset (Fin n)) : (lowest T W).card = min T W.card := by
  induction W using Finset.induction_on_max with
  | empty => simp [lowest]
  | insert a s ha ih =>
    have na : a ∉ s := fun h => lt_irrefl _ (ha a h)
    have e1 : (insert a s).filter (· < a) = s := by
      rw [filter_insert, if_neg (lt_irrefl a), filter_true_of_mem ha]
    have e2 : s.filter (fun i => ((insert a s).filter (· < i)).card < T) = lowest T s :=
      filter_congr fun i hi => by rw [filter_insert, if_neg (ha i hi).not_gt]
    rw [lowest, filter_insert, e1, e2, card_insert_of_notMem na]
    split
    · rw [card_insert_of_notMem fun h => na (lowest_subset s h), ih]; omega
    · omega

theorem card_le (W : Finset (Fin n)) : W.card ≤ n := by simpa using card_le_univ W

theorem trim_subset : ∀ k (W : Finset (Fin n)), trim R T k W ⊆ W
  | 0, _ => subset_rfl
  | k + 1, W => by
    unfold trim; split
    exacts [subset_rfl, (trim_subset k _).trans (erase_subset _ _)]

theorem trims : ∀ k (W : Finset (Fin n)), W.card ≤ k → Trims R T W (trim R T k W)
  | 0, W, h => ⟨.refl, .inr fun u (hu : u ∈ W) => absurd (card_pos.2 ⟨u, hu⟩) (by omega)⟩
  | k + 1, W, h => by
    unfold trim; split
    · rename_i e
      refine ⟨.refl, (lt_or_ge W.card T).imp_right fun hT u hu => ?_⟩
      have := least_none.1 e u
      simp only [hT, hu, true_and, not_or, not_lt] at this
      exact this
    · rename_i u e
      obtain ⟨h1, h2, h3⟩ := least_holds e
      obtain ⟨a, b⟩ := trims k (W.erase u) (by rw [card_erase_of_mem h2]; omega)
      exact ⟨.head ⟨h1, u, h2, h3, rfl⟩ a, b⟩

theorem leaf (W : Finset (Fin n)) : Leaf R T W (finish R T W) := by
  unfold finish; split
  · exact .test _ ‹_› (lowest_subset _) (by rw [lowest_card]; omega)
  · exact .skip (by omega)

theorem loops : ∀ k (W : Finset (Fin n)), W.card ≤ k → Loop R T ρ W (turns R T ρ k W)
  | 0, W, h => .stop _ _ (fun ⟨_, u, hu, _⟩ => absurd (card_pos.2 ⟨u, hu⟩) (by omega)) (leaf W)
  | k + 1, W, h => by
    unfold turns; split
    · rename_i e
      exact .stop _ _ (fun ⟨h1, u, h2, h3⟩ => least_none.1 e u ⟨h1, h2, h3⟩) (leaf W)
    · rename_i u e
      obtain ⟨h1, h2, h3⟩ := least_holds e
      refine .step W u _ _ _ _ h1 h2 h3 (trims n _ (card_le _)) (leaf _) (trims n _ (card_le _)) (loops k _ ?_)
      have := card_le_card (trim_subset (R := R) (T := T) n (W.erase u))
      rw [card_erase_of_mem h2] at this; omega

theorem search_is_run' : SearchIsRun := fun n _ _ _ W0 h =>
  .mk _ _ _ (lowest_subset _) (by rw [lowest_card]; omega) (trims n _ (card_le _)) (loops n _ (card_le _))

theorem finish_subset {W J : Finset (Fin n)} (h : J ∈ finish R T W) : J ⊆ W := by
  unfold finish at h; split at h
  · rw [List.mem_singleton.1 h]; exact (lowest_subset _).trans sdiff_subset
  · simp at h

theorem turns_subset : ∀ k (W : Finset (Fin n)), ∀ J ∈ turns R T ρ k W, J ⊆ W
  | 0, _, _, h => finish_subset h
  | k + 1, W, J, h => by
    unfold turns at h; split at h
    · exact finish_subset h
    · rcases List.mem_append.1 h with h | h
      · exact (finish_subset h).trans ((trim_subset _ _).trans sdiff_subset)
      · exact (turns_subset k _ J h).trans ((trim_subset _ _).trans (erase_subset _ _))

theorem sets_subset {W0 J : Finset (Fin n)} (h : J ∈ sets R T ρ W0) : J ⊆ W0 := by
  rcases List.mem_cons.1 h with rfl | h
  exacts [lowest_subset _, (turns_subset _ _ J h).trans (trim_subset _ _)]

end Refine.QuorumLock
