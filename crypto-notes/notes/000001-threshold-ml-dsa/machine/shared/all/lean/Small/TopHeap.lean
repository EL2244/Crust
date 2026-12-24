import Small.LowStart
import Small.Cut
import Lang.Link
/-! The run of a hash function on a heap with one block for each part and for the output. -/
namespace Small
open Threshold Threshold.Processor
open Lang

def wholes (ins : List Bytes) : List Region := ins.zipIdx.map fun (b, k) => ⟨k, 0, b.length⟩
def heapOf (ins : List Bytes) : St := ⟨#[], (ins.map (·.toArray)).toArray⟩
theorem wholes_at {ins : List Bytes} {j : Nat} {r : Region} (h : (wholes ins)[j]? = some r) :
    j < ins.length ∧ r = ⟨j, 0, (ins.getD j []).length⟩ := by
  have hj : j < ins.length := by simpa [wholes] using (List.getElem?_eq_some_iff.1 h).1
  simp [wholes, hj] at h
  simp [hj, ← h]
theorem heap_arr {ins : List Bytes} {j : Nat} : (heapOf ins).arr j = (ins.getD j []).toArray := by
  simp only [heapOf, St.arr, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases ins[j]? <;> rfl
theorem commits_quiet {t : Events} (h : noLeak t = []) : commits t = 0 := by
  induction t with
  | nil => rfl
  | cons e t ih => cases e <;> first | exact ih h | cases h
theorem start_view (g : Head) (ins : List Bytes) :
    Places.view (wholes ins ++ fresh ins.length g.locals) (g.frame [] (ins.map (·.toArray))) = g.frame [] (ins.map (·.toArray)) := by
  refine st_ext rfl (by simp [view_size, wholes, fresh, Head.frame]) fun a => ?_
  rw [view_arr]
  rcases at_parts (wholes ins) ins.length g.locals a with ⟨r, h1, h2⟩ | ⟨k, x, rfl, h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2]
  · obtain ⟨ha, rfl⟩ := wholes_at h1
    exact slice_all (by simp [frame_arr, List.getElem?_append_left, ha])
  · have e : (wholes ins).length = ins.length := by simp [wholes]
    rw [e]
    exact slice_all (by simp [frame_arr, List.getElem?_append_right, h1])
  · rw [frame_arr, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa [wholes] using h1)]
    exact slice_zero

theorem hasher_big (O : Oracle) (d : Dom) (parts : List Bytes) (y : Bytes) (hy : y.length < 2 ^ 64) {sc : List Nat}
    (hw : (hasher d parts.length).body.wf (hasher d parts.length).head false [] [] = .ok sc) :
    ∃ t m', Big O (fun _ => true) (hasher d parts.length).body
        (inner (hasher d parts.length).head (wholes (parts ++ [y])) (heapOf (parts ++ [y])))
        (entered (hasher d parts.length).head [] (heapOf (parts ++ [y]))) 0 t (some (m', 0)) ∧ noLeak t = [] ∧
      t ++ [.leak []] = hashLeaks d (parts.map (·.length)) y.length ∧
      (left (heapOf (parts ++ [y])) m').arr parts.length = (stream keccakOracle d parts.flatten y.length).toArray := by
  have ap := entry_apart (hasher d parts.length).head (parts ++ [y])
  have e1 : inner (hasher d parts.length).head (wholes (parts ++ [y])) (heapOf (parts ++ [y])) =
      wholes (parts ++ [y]) ++ fresh (parts ++ [y]).length (hasher d parts.length).head.locals := by simp [inner, heapOf]
  have e2 : entered (hasher d parts.length).head [] (heapOf (parts ++ [y])) =
      (hasher d parts.length).head.frame [] ((parts ++ [y]).map (·.toArray)) := by simp [entered, Head.frame, heapOf]
  change Apart _ (inner _ (wholes _) (heapOf _)) (entered _ [] (heapOf _)) at ap
  rw [e1, e2] at ap ⊢
  have tw := Stmt.twin (O := O) _ hw ap []
  rw [start_view] at tw
  obtain ⟨t, f1, f2, f3⟩ := hasher_full (O := O) d (parts.map (·.toArray)) y.toArray (by simpa using hy)
  have f4 := hasher_leaks (O := O) d (parts.map (·.toArray)) y.toArray (by simpa using hy)
  have e3 : parts.map (·.toArray) ++ [y.toArray] = (parts ++ [y]).map (·.toArray) := by simp
  rw [List.length_map] at f2
  rw [List.length_map, e3] at f1 f3 f4
  unfold full at f1 f3 f4
  rcases e : (hexec (askO O) keepAll (hasher d parts.length).body _ _).run.run [] with ⟨r, u⟩
  rw [e, f1] at tw
  obtain ⟨tw1, tw2⟩ := tw
  rw [← tw1] at f3 f4
  rcases r with _ | m'
  · exact tw2.elim
  obtain ⟨rfl, kp⟩ := tw2
  have q := commits_quiet f3
  have big := big_of_hexec (dur := fun _ => true) _ _ _ 0 _ _ e (no_fault f3)
  rw [upTo_passes (passes_quiet q 0), passes_quiet q 0, if_pos rfl, q] at big
  refine ⟨u, m', big, f3, by simpa [Function.comp_def] using f4, ?_⟩
  have at_ : Places.at (wholes (parts ++ [y]) ++ fresh (parts ++ [y]).length (hasher d parts.length).head.locals) parts.length =
      ⟨parts.length, 0, y.length⟩ := by simp [Places.at, wholes, List.getElem?_append_left]
  have sz : (m'.arr parts.length).size = y.length := by rw [kp.size]; simp [frame_arr, List.getElem?_append_left]
  have n : parts.length < m'.arrs.size := by rw [kp.n]; simp [Head.frame]
  rw [view_arr, at_, St.read, slice_all sz] at f2
  have : (parts.map (·.toArray)).flatMap (·.toList) = parts.flatten := by simp [List.flatMap_map, List.flatMap_id']
  rw [this, List.size_toArray] at f2
  rw [← f2]
  simp [left, heapOf, St.arr, Array.getD_eq_getD_getElem?, Array.getElem?_extract, n, Nat.succ_le_of_lt n]

end Small
