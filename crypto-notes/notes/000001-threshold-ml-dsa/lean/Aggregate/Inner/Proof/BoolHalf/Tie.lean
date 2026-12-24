import Aggregate.Circuit.Proof.MessageRows.Slot
import Aggregate.Inner.Statement.BoolHalf

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Circuit.Rounds.Circ.Slot.Each

namespace Aggregate.Iop.Inner.BoolProof

theorem slot_rows : (slotCirc []).genRows.length = 519 := by decide +kernel

theorem slot_units : (slotCirc []).units.map (fun u => (u.t0, decide (u.rc = Zerocheck.RC))) =
    (List.range 10).map fun u => (24 * u, true) := by decide +kernel

theorem form_each : Form eachCirc := by
  refine ⟨?_, ?_, ?_, fun u h => ?_⟩
  · rw [eachCirc, remap]; exact slotCirc_tl []
  · rw [eachCirc, remap, List.length_mapIdx]; exact units_length []
  · rw [eachCirc, remap, List.length_mapIdx]; exact slot_rows
  · have hl : u < (slotCirc []).units.length := by
      simpa [eachCirc, remap, List.length_mapIdx] using h
    have e := congrArg (fun l => l[u]?) slot_units
    simp only [List.getElem?_map, List.getElem?_range (show u < 10 by rwa [units_length] at hl),
      List.getElem?_eq_getElem hl, Option.map_some, Option.some.injEq, Prod.mk.injEq,
      decide_eq_true_eq] at e
    simp only [eachCirc, remap, List.getElem_mapIdx, List.map_id]
    exact e

theorem msgAt_zero {E : Type} [Field E] (zc : ℕ → E) : msgAt (fun _ => (0 : W)) zc = 0 := by
  simp [msgAt]

theorem _root_.Aggregate.Iop.Inner.one_message : OneMessageStmt := by
  intro E _ n s w zo zc hs
  have e : ∀ j, eqv n zo j * msgAt (fun i => if j < s then w i else 0) zc =
      if j < s then eqv n zo j * msgAt w zc else 0 := by
    intro j
    by_cases h : j < s
    · simp only [h, if_true]
    · simp only [h, if_false, msgAt_zero, mul_zero]
  rw [sum_congr rfl fun j _ => e j, ← sum_filter, sum_mul]
  exact sum_congr (by ext j; simp only [mem_filter, mem_range]; omega) fun _ _ => rfl

theorem pub_length : pub.length = 27 := by decide

theorem _root_.Aggregate.Iop.Inner.slot_tie : SlotTieStmt := by
  refine ⟨form_each, fun K E _ _ β B l n lr0 a hc hs hs2 hm hC i hi => ?_⟩
  have hj : l.slot i < B.s := by
    rw [hs, Decode.InnerStmt.slot]
    have : #{j ∈ l.bm | j < i} < #l.bm :=
      card_lt_card (filter_ssubset.2 ⟨i, hi, by simp⟩)
    omega
  have e1 : B.inSlot (l.slot i) =
      remap eachCirc (fun p k => if p ∈ pub then sw (l.M i) (pub.idxOf p) else k) id := by
    unfold Bool8.inSlot
    rw [hc]
    congr 1
    · funext p k
      by_cases hp : p ∈ pub
      · rw [if_pos hp, if_pos hp, hm i hi _ (by rw [← pub_length]; exact List.idxOf_lt_length_of_mem hp)]
      · rw [if_neg hp, if_neg hp, if_pos hj]
    · funext r; rw [if_pos hj]; rfl
  have e2 : remap eachCirc (fun p k => if p ∈ pub then sw (l.M i) (pub.idxOf p) else k) id =
      remap eachCirc (fun p k => if p ∈ pub then k ^^^ sw (l.M i) (pub.idxOf p) else k) id := by
    rw [eachCirc, remap_remap, remap_remap]
    congr 1
    funext p k
    by_cases hp : p ∈ pub <;> simp [hp]
  have := hC (l.slot i) (lt_of_lt_of_le hj hs2)
  rwa [e1, e2, with_words] at this

end Aggregate.Iop.Inner.BoolProof
