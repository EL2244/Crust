import Refine.GlazeLasting.Statement.Complete
/-! # The laws of a merged block and those of glaze-joined -/
noncomputable section
namespace Refine.GlazeLasting.Relation
open Finset Classical
open Glaze (F)
open GlazeJoined (Law entry times const ranged narrow)

variable (a : ℕ)
theorem place_inj : (joinedPlace a).Injective := fun x y h => by
  have := Nat.mod_lt a (show 0 < 4 by decide)
  unfold joinedPlace at h; split_ifs at h <;> omega
def carry : Law →ₗ[F] Law := ⟨⟨renamed a, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem on_entry (e : ℕ) {p : ℕ} (h : joinedPlace a e = p) : carry a (entry p) = entry e :=
  Prod.ext (funext fun x => by
    show Pi.single (M := fun _ => F) p 1 (joinedPlace a x) = Pi.single (M := fun _ => F) e 1 x
    simp only [Pi.single_apply, ← h, (place_inj a).eq_iff]) rfl
theorem on_times (e e' : ℕ) {p q : ℕ} (h : joinedPlace a e = p) (h' : joinedPlace a e' = q) : carry a (times p q) = times e e' :=
  Prod.ext rfl (Prod.ext (funext fun x => by
    show Pi.single (M := fun _ => F) (p, q) 1 (joinedPlace a x.1, joinedPlace a x.2) = Pi.single (M := fun _ => F) (e, e') 1 x
    simp only [Pi.single_apply, ← h, ← h', Prod.ext_iff, (place_inj a).eq_iff]) rfl)

theorem five {α : Type} (X E T U V : List α) : X ++ E ++ T ++ U ++ V = X ++ (E ++ (T ++ (U ++ V))) := by simp only [List.append_assoc]
theorem four {α : Type} (X E T U : List α) : X ++ E ++ T ++ U = X ++ (E ++ T ++ U) := by simp only [List.append_assoc]
theorem joins : Joins := by
  intro s t G m e1 e2 e3 e4 e5
  let a := t.attempt
  have pl : (∀ i, joinedPlace a (595 + i) = 603 + i) ∧ (∀ i ∈ range 257, joinedPlace a (338 + i) = 272 + i) ∧ (∀ i ∈ range 128, joinedPlace a i = i) ∧
      (∀ i ∈ range 128, joinedPlace a (131 + i) = 136 + i) ∧ ∀ i ∈ range 70, joinedPlace a (268 + i) = 533 + i := by
    refine ⟨fun i => ?_, fun i h => ?_, fun i h => ?_, fun i h => ?_, fun i h => ?_⟩ <;> (try rw [mem_range] at h) <;> unfold joinedPlace <;> split_ifs <;> omega
  obtain ⟨p1, p2, p3, p4, p5⟩ := pl
  have b1 (i) := on_entry a _ (p1 i); have b2 (i) := on_times a _ _ (p1 i) (p1 i)
  have a1 (i h) := on_entry a _ (p2 i h); have a2 (i h) := on_times a _ _ (p2 i h) (p2 i h)
  have k1 (i h) := on_times a _ _ (p3 i h) (p3 i h); have k2 (i h) := on_times a _ _ (p3 i h) (p4 i h)
  have f1 (i h) := on_entry a _ (p4 i h); have y1 (i h) := on_entry a _ (p5 i h)
  have c0 (x : F) : carry a (const x) = const x := rfl
  have n1 := on_entry a 128 (p := 132) rfl; have n2 := on_entry a 129 (p := 133) rfl; have n3 := on_entry a 259 (p := 268) rfl
  have n4 := on_entry a 260 (p := 269) rfl; have n5 := on_entry a 261 (p := 270) rfl; have n6 := on_entry a 262 (p := 271) rfl
  have n7 := on_entry a 263 (p := 264 + a % 4) rfl
  have t1 := on_times a 130 261 (p := 134) (q := 270) rfl rfl; have t2 := on_times a 128 128 (p := 132) (q := 132) rfl rfl
  have t3 := on_times a 128 259 (p := 132) (q := 268) rfl rfl; have t4 := on_times a 129 260 (p := 133) (q := 269) rfl rfl
  have t5 := on_times a 129 129 (p := 133) (q := 133) rfl rfl
  obtain ⟨X, E, T, Y, X', E', T', h, h', l1, l2, l3, l4, q1, q2⟩ : ∃ X E T Y X' E' T', Merged.laws s G m = X ++ (E ++ (T ++ Y)) ∧
      GlazeJoined.laws narrow t G m = X' ++ (E' ++ T') ∧ X'.length = 356 ∧ E.length = 4 ∧ T'.length = 70 ∧ E'.length = 8 ∧
      X'.map (carry a) = X ∧ T'.map (carry a) = T := by
    refine ⟨_, _, _, _, _, _, _, five _ _ _ _ _, four _ _ _ _, ?_, List.length_ofFn, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
    · rw [List.length_map, List.length_range]; rfl
    · simp only [List.length_append, List.length_ofFn]
    · rw [show narrow.bits = 603 from rfl, e1, e2, e3, e4, e5]
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
      refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (List.map_congr_left fun i _ => ?_) ?_) (List.map_congr_left fun j hj => ?_)) ?_
      · simp only [Function.comp, map_sub, b1, b2]
      · simp +contextual only [ranged, map_add, map_sub, map_smul, map_sum, c0, b1, a2, k1, n1, n2, n5, n6, t1, t2]
      · simp +contextual only [Function.comp, map_add, map_sub, map_smul, map_sum, a1, f1 j (mem_range.2 (List.mem_range.1 hj))]
      · simp +contextual only [ranged, map_add, map_sub, map_smul, map_sum, c0, b1, a1, k2, n3, n4, n7, t3, t4, t5, a]
    · rw [List.map_map]
      exact List.map_congr_left fun j hj => by
        simp +contextual only [Function.comp, map_add, map_sub, map_smul, map_sum, c0, a1, y1 j (mem_range.2 (List.mem_range.1 hj))]
  have old : (GlazeJoined.laws narrow t G m).map (renamed a) = X ++ (E'.map (carry a) ++ T) := by
    rw [← q1, ← q2, ← List.map_append, ← List.map_append, ← h']; rfl
  have lX : X.length = 356 := by rw [← q1, List.length_map, l1]
  have lT : T.length = 70 := by rw [← q2, List.length_map, l3]
  refine ⟨place_inj _, ?_, ?_⟩
  · rw [h, old, List.take_left' lX, List.take_left' lX]
  · rw [h, old, ← List.append_assoc, List.drop_left' (by rw [List.length_append, lX, l2]), List.take_left' lT, ← List.append_assoc,
      List.drop_left' (by rw [List.length_append, lX, List.length_map, l4])]

end Refine.GlazeLasting.Relation
