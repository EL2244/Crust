import ExactSeeds.Proof.RulesMarks
/-! # Witnesses and controls for the marks of a slot -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Common Protocol Proof

/-- The premise on the shape of places holds for the three parts of an attempt, of six, three and two polynomials. -/
theorem shapes : Part.low.width * Part.low.height = 6 * 256 ∧ Part.kept.width * Part.kept.height = 3 * 256 ∧
    Part.fresh.width * Part.fresh.height = 2 * 256 := by decide

/-- A sorting with one slot. -/
def oneSlot (n : ℕ) : Sorting n := ⟨1, one_pos, fun S => 1 < #S, fun _ h => h⟩
/-- A part with one live place, at distance 0 from the cut. -/
def onePlace {n : ℕ} (i : Fin (n * 256)) : Vec n (Kind × ℤ) := fun k => if k = i then (.live, 0) else (.far, 0)
theorem near_onePlace {n : ℕ} (i : Fin (n * 256)) : ({k | (onePlace i k).1 ≠ .far} : Finset (Fin (n * 256))) = {i} := by
  ext k; rw [mem_filter, mem_singleton]; by_cases h : k = i <;> simp [onePlace, h]
theorem markOf_onePlace {n : ℕ} (i : Fin (n * 256)) (w : ℕ) (e : Vec n ℤ) (d : Fp) :
    markOf (oneSlot n) w (fun k => leakAt (onePlace i k).1 (onePlace i k).2 (e k)) 0 0 d =
      if Table ((e i : Fp) + d) then 1 else 0 := by
  unfold markOf
  rw [near_leak, near_onePlace]
  simp [oneSlot, onePlace, leakAt]
theorem slotOf_onePlace {n : ℕ} (i : Fin (n * 256)) (w : ℕ) : slotOf (oneSlot n) w (onePlace i) 0 0 ((none, none), 0) =
    ⟨unit (some (i.val / w)), unit (some (i.val % w)), 0, unit (some (0 / 32)), unit (some (0 % 32)), 0⟩ := by
  unfold slotOf; dsimp only
  rw [near_onePlace]
  simp [oneSlot, onePlace]
theorem table_zero : Table 0 := by unfold Table; decide +kernel
theorem table_far : ¬ Table 300 := by unfold Table; decide +kernel

/-- Both marks occur on true replies: a live place at distance 0 is refused with no shift, and passes with a shift of 300. -/
theorem both_marks (i : Fin (3 * 256)) :
    markOf (oneSlot 3) 32 (fun k => leakAt (onePlace i k).1 (onePlace i k).2 0) 0 0 0 = 1 ∧
    markOf (oneSlot 3) 32 (fun k => leakAt (onePlace i k).1 (onePlace i k).2 300) 0 0 0 = 0 := by
  have h0 := markOf_onePlace i 32 (fun _ => 0) 0
  have h1 := markOf_onePlace i 32 (fun _ => 300) 0
  exact ⟨h0.trans (if_pos (by simpa using table_zero)), h1.trans (if_neg (by simpa using table_far))⟩
/-- Control. A false reply to Shift clears the mark of a place that is refused. So marks of 0 show that a part is clear on true
replies only, and the rows of Shift need their check. -/
theorem false_reply_clears (i : Fin (3 * 256)) :
    ¬ (oneSlot 3).Clear (fun k => leakAt (onePlace i k).1 (onePlace i k).2 0) ∧
    markOf (oneSlot 3) 32 (fun k => leakAt (onePlace i k).1 (onePlace i k).2 0) 0 0 300 = 0 := by
  refine ⟨fun h => ?_, (markOf_onePlace i 32 (fun _ => 0) 300).trans (if_neg (by simpa using table_far))⟩
  have := (markOf_clear (oneSlot 3) 32 _).2 h 0 one_pos
  rw [(both_marks i).1] at this
  exact one_ne_zero this
/-- Control. With too few rows for the places of the part, the vectors fetch nothing, and the mark is not that of the leak. -/
theorem needs_shape : ∃ (x : Vec 3 (Kind × ℤ)) (e : Vec 3 ℤ),
    let slot := slotOf (oneSlot 3) Part.fresh.width x 0 0 ((none, none), 0)
    slot.mark (slot.shift .fresh (entry e Part.fresh.width) 0 + 0) ≠
      markOf (oneSlot 3) Part.fresh.width (fun k => leakAt (x k).1 (x k).2 (e k)) 0 0 0 := by
  refine ⟨onePlace ⟨600, by norm_num⟩, fun _ => 300, ?_⟩
  dsimp only
  rw [markOf_onePlace, slotOf_onePlace, mark_number _ _ _ (by norm_num), if_pos, if_neg]
  · exact one_ne_zero
  · simpa using table_far
  · have : ∀ h ∈ range Part.fresh.height, (unit (some (600 / Part.fresh.width)) h : Fp) = 0 := fun h hh => by
      have : h < 16 := mem_range.1 hh
      exact if_neg fun e => by simp [Part.width] at e; omega
    simp only [Slot.shift]
    rw [sum_eq_zero fun h hh => by rw [this h hh, zero_mul]]
    simpa using table_zero
/-- Control. A live slot whose number is not the distance less the mask gives a mark that is not that of the leak. -/
theorem needs_number (i : Fin (3 * 256)) :
    let slot : Slot := ⟨unit (some (i.val / 32)), unit (some (i.val % 32)), 0, unit (some (300 / 32)), unit (some (300 % 32)), 0⟩
    slot.mark (slot.shift .kept (entry (0 : Vec 3 ℤ) 32) 0 + 0) ≠
      markOf (oneSlot 3) 32 (fun k => leakAt (onePlace i k).1 (onePlace i k).2 0) 0 0 0 := by
  dsimp only
  have h := shift_place .kept rfl i (0 : Vec 3 ℤ) 0 (unit (some (300 / 32))) (unit (some (300 % 32))) 0 0
  rw [(both_marks i).1, mark_number _ _ _ (by norm_num), if_neg]
  · exact zero_ne_one
  · rw [show Part.kept.width = 32 from rfl] at h
    rw [h]; simpa using table_far
end ExactSeeds.Witness
