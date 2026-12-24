import Refine.RangeKeys.Proof.DecodeSolve
/-! # Gaussian elimination finds a solution -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open Finset

/-- The entry of a list of rows. -/
def entry (rows : List Vals) (i k : ℕ) : Fq := (rows[i]!)[k]!
/-- What a row leaves over at u. -/
def gap (m : ℕ) (u row : ℕ → Fq) : Fq := ∑ k ∈ range m, row k * u k - row m
theorem gap_congr {m : ℕ} {u a b : ℕ → Fq} (h : ∀ k < m + 1, a k = b k) : gap m u a = gap m u b := by
  rw [gap, gap, h m (by omega), sum_congr rfl fun k hk => by rw [h k (by have := mem_range.1 hk; omega)]]
theorem gap_scale (m : ℕ) (u a : ℕ → Fq) (c : Fq) : gap m u (fun k => a k * c) = gap m u a * c := by
  simp only [gap, sub_mul, sum_mul]; congr 1; exact sum_congr rfl fun _ _ => by ring
theorem gap_sub (m : ℕ) (u a b : ℕ → Fq) (c : Fq) : gap m u (fun k => a k - c * b k) = gap m u a - c * gap m u b := by
  simp only [gap, sub_mul, mul_sub, mul_sum, sum_sub_distrib, mul_assoc]; ring

theorem eliminate_length (rows : List Vals) (top r col : ℕ) : (eliminate rows top r col).length = rows.length := by
  simp [eliminate]
theorem eliminate_rows {rows : List Vals} {n top r col : ℕ} (hl : ∀ v ∈ rows, v.length = n) (ht : top < rows.length)
    (hr : r < rows.length) : ∀ v ∈ eliminate rows top r col, v.length = n := by
  have a : rows[r]!.length = n := by rw [getElem!_pos rows r hr]; exact hl _ (List.getElem_mem _)
  have b : rows[top]!.length = n := by rw [getElem!_pos rows top ht]; exact hl _ (List.getElem_mem _)
  intro v hv
  rcases List.mem_or_eq_of_mem_set hv with hv | rfl
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    have : w.length = n := (List.mem_or_eq_of_mem_set hw).elim (hl w) (· ▸ b)
    rw [List.length_zipWith, List.length_map, a, this, min_self]
  · rw [List.length_map, a]
theorem eliminate_entry {rows : List Vals} {n top r col i k : ℕ} (hl : ∀ v ∈ rows, v.length = n) (ht : top < rows.length)
    (hr : r < rows.length) (hi : i < rows.length) (hk : k < n) : entry (eliminate rows top r col) i k =
      if i = top then entry rows r k * (entry rows r col)⁻¹ else entry rows (if i = r then top else i) k -
        entry rows (if i = r then top else i) col * (entry rows r k * (entry rows r col)⁻¹) := by
  have len : ∀ j < rows.length, rows[j]!.length = n := fun j hj => by
    rw [getElem!_pos rows j hj]; exact hl _ (List.getElem_mem _)
  have piv : (rows[r]!.map (· * ((rows[r]!)[col]!)⁻¹))[k]! = entry rows r k * (entry rows r col)⁻¹ := by
    rw [getElem!_pos _ k (by rw [List.length_map, len r hr]; exact hk), List.getElem_map, entry, entry,
      getElem!_pos rows[r]! k (by rw [len r hr]; exact hk)]
  rw [entry, getElem!_pos (eliminate rows top r col) i (by rw [eliminate_length]; exact hi)]
  simp only [eliminate, List.getElem_set, List.getElem_map]
  by_cases c : i = top
  · rw [if_pos c.symm, if_pos c, piv]
  · rw [if_neg (Ne.symm c), if_neg c, ← piv]
    have e : (if r = i then rows[top]! else rows[i]) = rows[if i = r then top else i]! := by
      by_cases d : i = r
      · rw [if_pos d.symm, if_pos d]
      · rw [if_neg (Ne.symm d), if_neg d, getElem!_pos rows i hi]
    have l : rows[if i = r then top else i]!.length = n := len _ (by split <;> assumption)
    rw [e, zipWith_eq_range _ _ _ (by rw [List.length_map, len r hr, l]), l, getElem!_pos _ k (by simpa using hk)]
    simp only [List.getElem_map, List.getElem_range, entry]

/-- After the first j columns, the pivots' columns are unit vectors, the rows below are zero, and no solution is lost or
gained. -/
structure Echelon (rows₀ : List Vals) (m j : ℕ) (rows : List Vals) (pv : List ℕ) : Prop where
  (len : rows.length = rows₀.length) (wide : ∀ v ∈ rows, v.length = m + 1) (few : pv.length ≤ rows.length)
  (rise : pv.Pairwise (· < ·)) (low : ∀ c ∈ pv, c < j)
  (unit : ∀ t < pv.length, ∀ i < rows.length, entry rows i pv[t]! = if i = t then 1 else 0)
  (zero : ∀ i, pv.length ≤ i → i < rows.length → ∀ k < j, entry rows i k = 0)
  (same : ∀ u, (∀ i < rows.length, gap m u (entry rows i) = 0) ↔ ∀ i < rows₀.length, gap m u (entry rows₀ i) = 0)

theorem Echelon.step {rows₀ m j rows pv r} (h : Echelon rows₀ m j rows pv) (hj : j < m)
    (hp : pivotRow rows pv.length j = some r) : Echelon rows₀ m (j + 1) (eliminate rows pv.length r j) (pv ++ [j]) := by
  obtain ⟨p1, p2, p3⟩ := pivotRow_some hp
  have ht : pv.length < rows.length := by omega
  have E := fun i k => eliminate_entry (col := j) (i := i) (k := k) h.wide ht p2
  have one : entry rows r j * (entry rows r j)⁻¹ = 1 := mul_inv_cancel₀ p3
  have low : ∀ t < pv.length, pv[t]! < j := fun t c => h.low _ (by rw [getElem!_pos pv t c]; exact List.getElem_mem _)
  refine ⟨(eliminate_length ..).trans h.len, eliminate_rows h.wide ht p2, by simp [eliminate_length]; omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.pairwise_append]
    exact ⟨h.rise, by simp, fun a ha b hb => List.mem_singleton.1 hb ▸ h.low a ha⟩
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact (h.low c hc).trans (by omega)
    · rw [List.mem_singleton.1 hc]; omega
  · intro t ht' i hi
    rw [eliminate_length] at hi
    by_cases c : t < pv.length
    · have := low t c
      rw [show (pv ++ [j])[t]! = pv[t]! by simp [List.getElem?_append_left c], E i _ hi (by omega),
        h.zero r p1 p2 _ this, zero_mul, mul_zero, sub_zero]
      by_cases a : i = pv.length
      · rw [if_pos a, if_neg (by omega)]
      · rw [if_neg a]
        by_cases b : i = r
        · rw [if_pos b, h.zero _ le_rfl ht _ this, if_neg (by omega)]
        · rw [if_neg b, h.unit t c i hi]
    · obtain rfl : t = pv.length := by simp at ht'; omega
      rw [show (pv ++ [j])[pv.length]! = j by simp, E i _ hi (by omega), one, mul_one, sub_self]
  · intro i h1 hi k hk
    rw [eliminate_length] at hi
    simp only [List.length_append, List.length_singleton] at h1
    rw [E i k hi (by omega), if_neg (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [h.zero r p1 p2 _ hk, h.zero _ (by split <;> omega) (by split <;> omega) _ hk]; simp
    · rw [one, mul_one, sub_self]
  · intro u
    rw [← h.same u, eliminate_length]
    have G : ∀ i < rows.length, gap m u (entry (eliminate rows pv.length r j) i) =
        if i = pv.length then gap m u (entry rows r) * (entry rows r j)⁻¹ else gap m u (entry rows (if i = r then pv.length else i)) -
          entry rows (if i = r then pv.length else i) j * (gap m u (entry rows r) * (entry rows r j)⁻¹) := fun i hi => by
      rw [gap_congr fun k hk => E i k hi hk]
      split
      · exact gap_scale ..
      · rw [gap_sub, gap_scale]
    refine ⟨fun a i hi => ?_, fun a i hi => ?_⟩
    · have z : gap m u (entry rows r) * (entry rows r j)⁻¹ = 0 := by simpa [G _ ht] using a _ ht
      have zr : gap m u (entry rows r) = 0 := (mul_eq_zero.1 z).resolve_right (inv_ne_zero p3)
      by_cases b : i = r
      · exact b ▸ zr
      by_cases c : i = pv.length
      · have := a r p2
        rwa [G r p2, if_neg (by omega), if_pos rfl, z, mul_zero, sub_zero, ← c] at this
      · have := a i hi
        rwa [G i hi, if_neg c, if_neg b, z, mul_zero, sub_zero] at this
    · rw [G i hi, a r p2, a _ (by split <;> assumption)]; simp

theorem echelon (rows : List Vals) (m : ℕ) (hl : ∀ r ∈ rows, r.length = m + 1) :
    ∀ j ≤ m, Echelon rows m j (reduced rows j).1 (reduced rows j).2
  | 0, _ => ⟨rfl, hl, by simp [reduced], by simp [reduced], by simp [reduced], by simp [reduced], by simp, fun _ => Iff.rfl⟩
  | j + 1, hj => by
    have h := echelon rows m hl j (by omega)
    rw [reduced]
    cases hp : pivotRow (reduced rows j).1 (reduced rows j).2.length j with
    | some r => exact h.step (by omega) hp
    | none =>
      refine { h with low := fun c hc => (h.low c hc).trans (by omega), zero := fun i h1 hi k hk => ?_ }
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact h.zero i h1 hi k hk
      · simpa [h1, entry] using List.find?_eq_none.1 hp i (List.mem_range.2 hi)

theorem solve_gap (rows : List Vals) (m : ℕ) (hl : ∀ r ∈ rows, r.length = m + 1) (u : ℕ → Fq)
    (hu : ∀ i < rows.length, gap m u (entry rows i) = 0) :
    ∀ i < rows.length, gap m ((solve rows m)[·]!) (entry rows i) = 0 := by
  have h := echelon rows m hl m le_rfl
  generalize hs : reduced rows m = s at h
  have nd : s.2.Nodup := h.rise.imp Nat.ne_of_lt
  have sol : ∀ c < m, (solve rows m)[c]! = if c ∈ s.2 then entry s.1 (s.2.idxOf c) m else 0 := fun c hc => by
    rw [solve, hs, getElem!_pos _ c (by simpa using hc)]
    simp only [List.getElem_map, List.getElem_range, entry]
  refine (h.same _).1 fun i hi => ?_
  by_cases c : i < s.2.length
  · have mem : s.2[i]! ∈ s.2 := by rw [getElem!_pos s.2 i c]; exact List.getElem_mem _
    rw [gap, sum_eq_single s.2[i]! (fun k hk ne => ?_) fun hk => absurd (mem_range.2 (h.low _ mem)) hk]
    · rw [h.unit i c i hi, if_pos rfl, sol _ (h.low _ mem), if_pos mem, getElem!_pos s.2 i c, nd.idxOf_getElem]; simp
    · rw [sol k (mem_range.1 hk)]
      split
      · rename_i hk'
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hk'
        rw [← getElem!_pos s.2 t ht, h.unit t ht i hi, if_neg (fun e => ne (by rw [e, getElem!_pos s.2 t ht])), zero_mul]
      · exact mul_zero _
  · have z := h.zero i (by omega) hi
    have := (h.same u).2 hu i hi
    rw [gap, sum_eq_zero fun k hk => by rw [z k (mem_range.1 hk), zero_mul]] at this ⊢
    exact this

end Refine.RangeKeys
