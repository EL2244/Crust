import MoulinProg.CFacts
/-! Lists of products by relation, and interpolation over renamed points. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)

theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left h]
theorem row_get {α β δ : Type} (L : List (Nat × α)) (h : Nat → δ → β) (G : α → δ) (t : Nat) (d : β) (d0 : δ) :
    (L.map fun p => h p.1 (G p.2)).getD t d =
      if t < L.length then h ((L.map (·.1)).getD t 0) ((L.map fun p => G p.2).getD t d0) else d := by
  split
  · next ht => simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
  · next ht => simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt ht)]
/-- The products of the relations g 0, .., g (n - 1), each with the number of its relation. -/
def numbered {α : Type} (g : Nat → List α) (n : Nat) : List (Nat × α) := (List.range n).flatMap fun k => (g k).map fun p => (k + 1, p)
theorem numbered_fst {α : Type} (g : Nat → List α) (n : Nat) (l : List (Nat × Nat))
    (h : (List.range n).map (fun k => (g k).length) = l.flatMap fun s => List.replicate s.1 s.2) : (numbered g n).map (·.1) = segRows l 0 := by
  rw [← segRows_eq l _ n h, numbered, List.map_flatMap]
  exact flatMap_congr' fun k _ => by simp [Function.comp_def, List.map_const']
theorem numbered_map {α β : Type} (g : Nat → List α) (n : Nat) (F : Nat × α → β) :
    (numbered g n).map F = (List.range n).flatMap fun k => (g k).map fun p => F (k + 1, p) := by
  simp only [numbered, List.map_flatMap, List.map_map, Function.comp_def]

section
variable {F : Type} [Lean.Grind.Field F]
theorem interp_pts {pt pt' : Nat → F} {S : List Nat} (h : ∀ i ∈ S, pt i = pt' i) (v : Nat → F) (x : F) : interp pt S v x = interp pt' S v x :=
  lsum_congr fun i hi => congrArg (· * v i) (lprod_congr fun j hj => by rw [h i hi, h j (List.mem_filter.1 hj).1])
theorem interp_perm {pt : Nat → F} {S S' : List Nat} (h : S.Perm S') (v : Nat → F) (x : F) : interp pt S v x = interp pt S' v x := by
  unfold interp lag
  rw [lsum_perm h]
  exact lsum_congr fun i _ => by rw [lprod_perm (h.filter _)]
theorem interp_map {pt : Nat → F} {S : List Nat} {g : Nat → Nat} (h : ∀ a ∈ S, ∀ b ∈ S, g a = g b → a = b) (v : Nat → F) (x : F) :
    interp pt (S.map g) v x = interp (fun j => pt (g j)) S (fun j => v (g j)) x := by
  unfold interp lag
  rw [lsum_map]
  refine lsum_congr fun i hi => ?_
  rw [List.filter_map, lprod_map, List.filter_congr (q := fun j => decide (j ≠ i)) fun j hj => by
    simp only [Function.comp_def, decide_eq_decide]; exact ⟨fun a b => a (b ▸ rfl), fun a b => a (h j hj i hi b)⟩]
end
/-- The exponent of point j of the first fold. -/
def expo (M j : Nat) : Nat := if j < M then 2 * j else 2 * (j - M) + 1
theorem expo_perm {M : Nat} (h : 1 ≤ M) : (List.range (2 * M - 1)).Perm ((List.range (2 * M - 1)).map (expo M)) := by
  refine (List.perm_ext_iff_of_nodup List.nodup_range (List.pairwise_map.2 (List.nodup_range.imp fun ne e => ne (by
    unfold expo at e; split at e <;> split at e <;> omega)))).2 fun a => ?_
  · rw [List.mem_map, List.mem_range]
    refine ⟨fun ha => ?_, fun ⟨j, hj, e⟩ => ?_⟩
    · by_cases c : a % 2 = 0
      · exact ⟨a / 2, List.mem_range.2 (by omega), by unfold expo; rw [if_pos (by omega)]; omega⟩
      · exact ⟨M + a / 2, List.mem_range.2 (by omega), by unfold expo; rw [if_neg (by omega)]; omega⟩
    · have := List.mem_range.1 hj
      unfold expo at e; split at e <;> omega
end Threshold.JPf
