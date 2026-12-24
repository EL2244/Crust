import NistP.Vartime.Recode.Passes
/-! # How many steps are planned -/
namespace NistP.Vartime.Recode
open Isa NistP.Shell

variable {c : SlotParams} {k : ℕ → W} {widths signs : W} {rows : List ℕ}

theorem rowSteps_le {t len : ℕ} (hw : 1 ≤ (widthOf widths t).toNat) (hk : wordsValue k c.W (t * c.stride) < 2 ^ len) :
    (rowSteps c k widths signs t).length ≤ len / (widthOf widths t).toNat + 1 := by
  have := (booth_bounds (t := t) (neg := signs.getLsbD t) hw 0 (x := 2 * wordsValue k c.W (t * c.stride)) (L := len + 1)
    (by rw [pow_succ]; omega)).2
  rw [← Nat.add_div_right _ hw, Nat.le_div_iff_mul_le hw, rowSteps]; omega

/-- STATUS: For numbers that suit and are below `2 ^ len t`, at most the sum of `len t / width t + 1` over the rows are planned. -/
theorem planned_length (h : Suits c rows k widths) (len : ℕ → ℕ) (hk : ∀ t < 4, t ∈ rows → wordsValue k c.W (t * c.stride) < 2 ^ len t) :
    (planned c rows k widths signs).length ≤
      ((List.range 4).map fun t => if t ∈ rows then len t / (widthOf widths t).toNat + 1 else 0).sum := by
  rw [planned_eq, List.length_mergeSort, rowsOf, List.length_flatMap]
  refine List.sum_le_sum fun t ht => ?_
  have ht := List.mem_range.1 ht
  split
  · exact rowSteps_le (by have := (Suits.row h ht ‹_›).2.2.1; omega) (hk t ht ‹_›)
  · exact le_rfl

/-- STATUS: P-384 and P-521: for numbers that suit, no step is planned exactly if all are zero. -/
theorem planned_eq_nil (hc : Ours c) (h : Suits c rows k widths) :
    planned c rows k widths signs = [] ↔ ∀ t < 4, t ∈ rows → wordsValue k c.W (t * c.stride) = 0 := by
  rw [planned_eq, ← List.length_eq_zero_iff, List.length_mergeSort, List.length_eq_zero_iff, rowsOf, List.flatMap_eq_nil_iff]
  refine forall_congr' fun t => ?_
  rw [List.mem_range]
  refine imp_congr_right fun ht => ?_
  split
  · rename_i hr
    have r := Suits.row h ht hr
    refine ⟨fun e _ => ?_, fun e => by rw [rowSteps, e hr, booth_zero]⟩
    have := (boothSteps_spec (p := 0) (x := 2 * wordsValue k c.W (t * c.stride)) (by have := r.2.2.1; omega : 2 ≤ (widthOf widths t).toNat) t (signs.getLsbD t)).2 t
    rw [← rowSteps, e, ite_eq_left rfl, boothRest] at this
    change (0 : ℤ) = _ at this
    split at this <;> omega
  · simp [*]

/-- The widths with which the design calls `vt_plan2` and `vt_plan4`. -/
def widthsTwo (c : SlotParams) : List W := if c.W = 6 then [0x010a0106, 0x010a0107, 0x01090107] else [0x01090106, 0x01090107]
def widthsFour (c : SlotParams) : List W := if c.W = 6 then [0x09090606, 0x090a0606] else [0x09090606, 0x08090606, 0x08090505]

/-- STATUS: P-384 and P-521: any two numbers below `2 ^ bits`, with zero words behind, suit the planner with the widths of the method, and their steps fit its room. -/
theorem room_two (hc : Ours c) (hw : widths ∈ widthsTwo c) (hk : ∀ t ∈ [0, 2], wordsValue k (c.W + 2) (t * c.stride) < 2 ^ c.bits) :
    Suits c [0, 2] k widths ∧ (planned c [0, 2] k widths signs).length ≤ c.most := by
  have w : (∀ t < 4, if t ∈ [0, 2] then 5 ≤ (widthOf widths t).toNat ∧ (widthOf widths t).toNat ≤ 10 else widthOf widths t = 1) ∧
      ((List.range 4).map fun t => if t ∈ [0, 2] then c.bits / (widthOf widths t).toNat + 1 else 0).sum ≤ c.most := by
    rcases hc with rfl | rfl
    · rcases List.mem_cons.1 hw with rfl | hw
      · decide
      · rcases List.mem_pair.1 hw with rfl | rfl <;> decide
    · rcases List.mem_pair.1 hw with rfl | rfl <;> decide
  have s : Suits c [0, 2] k widths := fun t ht => by
    have := w.1 t ht
    split <;> rename_i hr
    · exact ⟨hk t hr, by rwa [ite_eq_left hr] at this⟩
    · rwa [ite_eq_right hr] at this
  exact ⟨s, (planned_length s (fun _ => c.bits) fun t ht hr => words_short hc (Suits.row s ht hr) ▸ hk t hr).trans w.2⟩

/-- STATUS: P-384 and P-521: four numbers, with zero words behind, suit the planner with the widths of the method, and their steps fit its room, if the last two are the parts of a number
below `2 ^ bits` that is cut at bit `bits / 2`, and the lengths of the first two are at most `bits` each and `bits + 43` together. -/
theorem room_four (hc : Ours c) (hw : widths ∈ widthsFour c) {l₀ l₁ : ℕ} (hl : l₀ + l₁ ≤ c.bits + 43) (h₀ : l₀ ≤ c.bits) (h₁ : l₁ ≤ c.bits)
    (hk : ∀ t < 4, wordsValue k (c.W + 2) (t * c.stride) < 2 ^ [l₀, l₁, c.bits / 2, c.bits - c.bits / 2].getD t 0) :
    Suits c [0, 1, 2, 3] k widths ∧ (planned c [0, 1, 2, 3] k widths signs).length ≤ c.most := by
  have w : (∀ t < 4, 5 ≤ (widthOf widths t).toNat ∧ (widthOf widths t).toNat ≤ 10) ∧ widthOf widths 1 = widthOf widths 0 ∧
      (c.bits + 43) / (widthOf widths 0).toNat + 2 + (c.bits / 2 / (widthOf widths 2).toNat + 1) +
        ((c.bits - c.bits / 2) / (widthOf widths 3).toNat + 1) ≤ c.most := by
    rcases hc with rfl | rfl
    · rcases List.mem_pair.1 hw with rfl | rfl <;> decide
    · rcases List.mem_cons.1 hw with rfl | hw
      · decide
      · rcases List.mem_pair.1 hw with rfl | rfl <;> decide
  have s : Suits c [0, 1, 2, 3] k widths := fun t ht => by
    rw [ite_eq_left (by interval_cases t <;> decide)]
    refine ⟨(hk t ht).trans_le (Nat.pow_le_pow_right (by decide) ?_), w.1 t ht⟩
    interval_cases t <;> simp <;> omega
  refine ⟨s, (planned_length s _ fun t ht hr => words_short hc (Suits.row s ht hr) ▸ hk t ht).trans (le_trans ?_ w.2.2)⟩
  have a := (Nat.add_div_le_add_div l₀ l₁ (widthOf widths 0).toNat).trans (Nat.div_le_div_right hl)
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.mem_cons, true_or, or_true, ite_true, List.getD_cons_zero, List.getD_cons_succ, w.2.1]
  omega

end NistP.Vartime.Recode
