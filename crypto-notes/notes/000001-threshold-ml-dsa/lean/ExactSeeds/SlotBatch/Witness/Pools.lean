import ExactSeeds.SlotBatch.Proof.Prep.Pools
import ExactSeeds.SlotBatch.Witness.Full
import ExactSeeds.Witness.RoundsPools
/-! # Witness: one pool of nonce lines and one of digit lines, with the counts of the specification -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness.Full
open Classical Finset Prep Prep.Design
open Batch
open Common hiding shown
open ExactSeeds.Batch (longLines shortLines)
open ExactSeeds.Witness (layouts pool_sizes)
open scoped ENNReal BigOperators

variable (κ : Eight) (A : Mat)
/-- All parts and lines stand in the first slot. -/
@[reducible] def onePool : Design 25 := { bare κ A with
  lines r := longLines (768 * r.kept + 512 * r.fresh)
  digits r u := if u = (.low, false) then shortLines (2 * (26 * r.attempts.length + 17 * r.kept + 15 * r.fresh)) else 0
  fill r := Proof.Batch.stocks (coefficients r) (fun _ => slot 0) fun _ => slot 0
  seat r := Proof.Batch.stocks (seats r fun P => (layouts P).slots) (fun _ => (slot 0, slot 0)) fun _ => (slot 0, slot 0) }
@[reducible] def oneSlot : (onePool κ A).Pattern :=
  ⟨fun _ _ _ => slot 0, fun _ _ _ _ => slot 0, fun _ _ _ => slot 0, fun _ _ _ => slot 0, none, none⟩
/-- **The pools of an unpacked batch on a circulant code.** A request for at most 64 parts of each kind gives all its output but for `1/29`.
One attempt on new parts has 1,502 nonce lines and 137 digit lines. -/
theorem pools_met : let D := onePool κ A
    D.batch.Sound ∧ (∀ r, D.lines r = longLines (768 * r.kept + 512 * r.fresh) ∧
      ∑ u, D.digits r u = shortLines (2 * (26 * r.attempts.length + 17 * r.kept + 15 * r.fresh))) ∧
    (longLines (768 + 512) = 1502 ∧ shortLines (2 * (26 + 17 + 15)) = 137) ∧
    ∀ r : BatchReq 25, (∀ P, made r P ≤ 64) → (∀ p ∈ r.attempts, (p.1.1 = 0 → p.1.2 < r.kept) ∧ (p.2.1 = 0 → p.2.2 < r.fresh)) →
      mean (openings D.batch r) (fun o => ind (¬ ∀ P, ∀ i < made r P, o.Gives D.batch 0 r P i)) ≤ 1 / 29 := by
  intro D
  have all (r) : ∑ u, D.digits r u = shortLines (2 * (26 * r.attempts.length + 17 * r.kept + 15 * r.fresh)) := by simp [D]
  refine ⟨⟨ExactSeeds.Proof.forms.1, ExactSeeds.Proof.forms.2.2.1 4 (by decide) (by decide), ExactSeeds.Witness.layouts_cover⟩,
    fun r => ⟨rfl, all r⟩, ⟨pool_sizes.1, pool_sizes.2.2⟩, fun r few names => ?_⟩
  have a : r.attempts.length ≤ 64 := few .low
  have b : r.kept ≤ 64 := few .kept
  have c : r.fresh ≤ 64 := few .fresh
  have places : (coefficients r).length = 768 * r.kept + 512 * r.fresh := by
    simp only [coefficients, List.length_append, List.length_product, List.length_range, List.length_singleton]
    omega
  have seated : (seats r fun P => (D.lay P).slots).length = 2 * (26 * r.attempts.length + 17 * r.kept + 15 * r.fresh) := by
    change (seats r fun P => (layouts P).slots).length = _
    rw [seats, show [Part.low, .kept, .fresh] ×ˢ [false, true] = [(.low, false), (.low, true), (.kept, false), (.kept, true), (.fresh, false),
      (.fresh, true)] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_product, List.length_range, List.length_singleton,
      List.length_nil, made, show (layouts .low).slots = 26 from rfl, show (layouts .kept).slots = 17 from rfl,
      show (layouts .fresh).slots = 15 from rfl]
    omega
  refine (Proof.stockedAtPools _ D (oneSlot κ A) r {slot 0} {(slot 0, slot 0)} ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    names (fun s => ?_) fun s s' => ?_).trans ?_
  · by_cases e : slot 0 = s
    · simp only [Pattern.line, e, decide_true, List.filter_true, places, filter_true, card_range, mem_singleton, not_true, false_imp_iff, true_and]
      exact ⟨by omega, by omega, le_rfl⟩
    · simp [Pattern.line, e, longLines]
  · by_cases e : slot 0 = s ∧ slot 0 = s'
    · obtain ⟨rfl, rfl⟩ := e
      simp only [Pattern.line, and_self, decide_true, List.filter_true, seated, filter_true, card_range, mem_singleton, not_true, false_imp_iff,
        true_and, all]
      exact ⟨by omega, le_rfl⟩
    · simp [Pattern.line, e, shortLines]
  · rw [card_singleton, card_singleton, ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
end ExactSeeds.SlotBatch.Witness.Full
