import Pingo.Game.Inner.Locks.Plant
import Pingo.Game.Inner.Ledger.Agree

/-! # Pingo: a named scene, read on merged tapes -/
noncomputable section
namespace Pingo.Game.Locks
open Classical Finset Function
open Common Coin Relation
variable {Γ : Family} {C : Finset (Party Γ)} (few : #C ≤ Γ.row.f) (s : St Γ) (L : Layout Γ) (x : Scene Γ) (vw : Dig) (i : Place Γ)

theorem named_keys (t : Streams Γ) : (named few s L x vw i).keys t (vw, L.S i) =
    cellsAt (merge C L s.tapes (plant s.hid t)) L (.elem (.key vw (L.S i))) := by
  rw [cellsAt_merge_mix]; rfl
theorem named_blinds (t : Streams Γ) : (named few s L x vw i).blinds t (vw, L.S i) =
    cellsAt (merge C L s.tapes (plant s.hid t)) L (.elem (.blind vw (L.S i))) := by
  rw [cellsAt_merge_mix]; rfl
theorem named_sends (r : Lasting.OnLine Γ.row) (t : Streams Γ) (j : Place Γ) : (named few s L x vw i).sends t (vw, L.S i) j =
    x.partAt (merge C L s.tapes (plant s.hid t)) L vw i j := by
  rw [Seeds.Lock.Scene.sends, named_keys, named_blinds, Scene.partAt, Seeds.part, Seeds.part, pads_merge_elem r]
  simp only [← (alike_plant s.hid t).pointAt]
  rfl
theorem named_secret (t : Streams Γ) : (named few s L x vw i).secret t (vw, L.S i) =
    keyAt (merge C L s.tapes (plant s.hid t)) L vw i := by
  rw [Seeds.Lock.Scene.secret, named_keys]; rfl
theorem named_term : (named few s L x vw i).term = -∑ q, if L.S q ∈ C then x.partAt s.tapes L vw i q else 0 := by
  rw [Seeds.Lock.Scene.term, ← sum_filter]
  refine congrArg _ (sum_congr rfl fun q hq => ?_)
  simp only [named, Scene.partAt, St.at, agree_merge.pointAt (mem_filter.1 hq).2]
theorem named_key : value (without i (named few s L x vw i).key) = keyAt s.tapes L vw i := rfl
theorem named_delta (h : ∀ p, L.S (x.item p).p ∉ C → (x.item p).delta (s.at C L) L = 0) :
    (named few s L x vw i).delta = 0 ↔ x.Clears s.tapes L C := by
  rw [← (agree_merge (L := L) (H := s.hid)).clears, Scene.Clears, sum_filter]
  show ∑ p, x.γ p * (x.item p).delta (s.at C L) L = 0 ↔ _
  refine Eq.congr_left (sum_congr rfl fun p _ => ?_)
  split_ifs with c
  · rfl
  · rw [h p c, mul_zero]
@[simp] theorem named_corrupt {q : Place Γ} : q ∈ (named few s L x vw i).corrupt ↔ L.S q ∈ C := mem_within
@[simp] theorem named_keeper : (named few s L x vw i).keeper = i := rfl
/-- A scene reads the tapes and the table of the state alone. -/
theorem named_congr {s' : St Γ} (h : s'.tapes = s.tapes) (h' : s'.hid = s.hid) : named few s' L x vw i = named few s L x vw i := by
  simp only [named, St.at, h, h']
end Pingo.Game.Locks
