import Rime.Estimates.Proof.ShownPlan
noncomputable section
namespace Rime.Estimates.Shown
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Gs ρ W)}
theorem mem_places {p : Fin ρ.n × Fin ρ.n} :
    p ∈ places C' ↔ p.1 ∉ C'.1 ∧ p.2 ∉ C'.1 ∧ p.1 ≤ p.2 ∧ (ρ.noise p.1 p.2).isSome := by
  obtain ⟨i, j⟩ := p
  unfold places Row.noise
  rcases eq_or_ne j i with rfl | h
  · cases ρ.own <;> by_cases u : ρ.u1 = 0 ∧ ρ.u2 = 0 <;> simp [u]
  · have e (a : Fin ρ.n) : ¬ (a = i ∧ a = j) := fun q => h (q.2.symm.trans q.1)
    have l : i < j ↔ i ≤ j := ⟨le_of_lt, fun q => lt_of_le_of_ne q h.symm⟩
    cases ρ.own <;> by_cases u : ρ.u1 = 0 ∧ ρ.u2 = 0 <;> simp [u, h, e, l, and_assoc]
theorem nodup_places : (places C').Nodup := by
  unfold places
  refine List.nodup_append.2 ⟨by split_ifs; exacts [List.nodup_nil, nodup_toList _], ?_, fun a ha b hb q => ?_⟩
  · cases ρ.own
    exacts [List.nodup_nil, (nodup_toList _).map fun _ _ q => (Prod.mk.inj q).1]
  · subst q
    cases o : ρ.own with
    | none => rw [o] at hb; cases hb
    | some _ =>
      rw [o] at hb
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
      split_ifs at ha
      · cases ha
      · exact lt_irrefl _ (mem_filter.1 (mem_toList.1 ha)).2
theorem family_places (h : 0 < ρ.t) (h' : ρ.t ≤ ρ.n) : (places C').map (fun p => ρ.noise p.1 p.2) = ρ.family.map some := by
  have m : #C'.1ᶜ = ρ.n - ρ.t + 1 := by
    have : #C'.1 = ρ.t - 1 := C'.2
    rw [card_compl, Fintype.card_fin, this]; show ρ.n - (ρ.t - 1) = _; omega
  unfold places Row.family
  rw [List.map_append, List.map_append]
  congr 1
  · split_ifs with u
    · rfl
    · rw [List.map_replicate, ← m, ← card_product_filter_lt, ← length_toList]
      refine List.map_eq_replicate_iff.2 fun p hp => ?_
      rw [Row.noise, if_neg (mem_filter.1 (mem_toList.1 hp)).2.ne', if_neg u]
  · cases o : ρ.own with
    | none => rfl
    | some v =>
      simp only [Option.elim_some, List.map_replicate, List.map_map, ← m, ← length_toList]
      exact List.map_eq_replicate_iff.2 fun p _ => by simp [Row.noise, o]
theorem noise_symm (i j : Fin ρ.n) : ρ.noise (min i j) (max i j) = ρ.noise i j := by
  unfold Row.noise
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]; simp only [eq_comm (a := i)]
theorem place_iff {i j : Fin ρ.n} : (min i j, max i j) ∈ places C' ↔ i ∉ C'.1 ∧ j ∉ C'.1 ∧ (ρ.noise i j).isSome := by
  rw [mem_places, noise_symm]
  rcases le_total i j with h | h
  · simp [h]
  · simp only [min_eq_right h, max_eq_left h, h, true_and]; exact and_left_comm
end Rime.Estimates.Shown
