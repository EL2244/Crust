import QuorumLock.Proof.Span.Relation
/-! # A relation can occur, and with no multipliers it always occurs

The toy has four parties with one corrupt, so `D = 2`, over the field of five elements. Two honest parties vote, at the
points 1 and 2, for two messages. -/
open Finset
open scoped BigOperators

namespace QuorumLock

/-- The points of the two voters. -/
def tx : Fin 2 → ZMod 5 := fun i => (i : ZMod 5) + 1

theorem tx_inj : Function.Injective tx := by decide
theorem tx_ne : ∀ i, tx i ≠ 0 := by decide

/-- The premises of `RelationBound` hold together. -/
theorem toy_hyps : Function.Injective tx ∧ (∀ i, tx i ≠ 0) ∧ 3 ≤ Fintype.card (ZMod 5) ∧ 3 * 1 + 1 ≤ 4 ∧ 1 ≤ 1 ∧
    Fintype.card (Fin 2) ≤ 4 - 1 ∧ 2 ≤ Fintype.card (Fin 2) ∧ 4 - 1 - 1 = 2 :=
  ⟨tx_inj, tx_ne, by simp, by norm_num, le_rfl, by simp, by simp, rfl⟩

theorem toy_rel : SmallRelation (G := Fin 2) 1 2 tx (fun _ _ => (0 : ZMod 5)) := by
  refine ⟨{none, some 0, some 1}, fun a => match a with | none => 0 | some i => i,
    fun a => match a with | none => 3 | some 0 => 4 | some 1 => 3, by simp, ?_, ?_, ?_, ?_⟩
  · intro a ha; fin_cases a <;> simp_all <;> decide
  · intro g; fin_cases g
    · exact ⟨none, by simp, rfl⟩
    · exact ⟨some 1, by simp, rfl⟩
  · intro g; fin_cases g <;> decide
  · funext k i
    fin_cases k <;> fin_cases i <;> simp [tensor, mult, point, tx, Finset.sum_insert] <;> decide

theorem toy_pos : 0 < tableProb (F := ZMod 5) (G := Fin 2) 1 (SmallRelation 1 2 tx) := by
  classical
  unfold tableProb
  apply div_pos
  · norm_cast
    apply Finset.card_pos.2
    exact ⟨fun _ _ => 0, Finset.mem_filter.2 ⟨by simp, toy_rel⟩⟩
  · norm_cast

theorem relation_without_multipliers : ∀ H : Fin 2 → Fin 0 → ZMod 5, SmallRelation (G := Fin 2) 0 2 tx H := by
  intro H
  refine ⟨{none, some 0, some 1}, fun a => match a with | none => 0 | some i => i,
    fun a => match a with | none => 3 | some 0 => 4 | some 1 => 3, by simp, ?_, ?_, ?_, ?_⟩
  · intro a ha; fin_cases a <;> simp_all <;> decide
  · intro g; fin_cases g
    · exact ⟨none, by simp, rfl⟩
    · exact ⟨some 1, by simp, rfl⟩
  · intro g; fin_cases g <;> decide
  · funext k i
    fin_cases k <;> fin_cases i <;> simp [tensor, mult, point, tx, Finset.sum_insert] <;> decide

/-- **The event of `RelationBound` is not empty**: it occurs when two messages get equal multipliers. -/
theorem relation_occurs : 0 < tableProb (F := ZMod 5) (G := Fin 2) 1 (Relation 1 2 tx) :=
  toy_pos.trans_le (tableProb_mono 1 fun H h => relation_of_small 1 2 tx H h)

/-- **Control: with no multipliers the relation always exists.** -/
theorem relation_always (H : Fin 2 → Fin 0 → ZMod 5) : Relation (G := Fin 2) 0 2 tx H :=
  relation_of_small 0 2 tx H (relation_without_multipliers H)

/-- **Control: with no multipliers a vote for one message gives the key of a message that has no vote** (for `D = 1`). -/
theorem key_in_span_without_multipliers {F : Type} [Field F] (x : Unit → F) (H : Fin 2 → Fin 0 → F) :
    KeyInSpan 0 1 x H (fun _ => some 1) := by
  refine ⟨0, by decide, Submodule.subset_span ⟨(), 1, rfl, ?_⟩⟩
  funext k i
  fin_cases k; fin_cases i
  simp [tensor, mult]

end QuorumLock
