import RobustTables.Proof.Joined.RowsSpread
import RobustTables.Proof.Joined.RowsZone

/-! # The joined account of a run: the inputs and the row for the entry -/
noncomputable section
namespace RobustTables.Knots.Values
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open RobustTools (Quad Claim Checks)
open Groups (Row Grouped)
open Rowing (sum_range' sum_flatMap sum_zipIdx)
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] (b : Name) (j : p.Party) (u : J.R.Sight) (e : J.R.Λ) (v : J.Held)

omit [Fintype X.R.Slot] in
theorem opened_out {s : X.R.Slot} (hs : s ∉ J.R.zone b) : u.opened b s = 0 := by
  unfold Course.Sight.opened
  split
  exacts [if_neg hs, rfl]
/-- The rest of the row for the entry reads no input. -/
theorem rest_entry (z z' : ℕ → J.Y.Λ) : (onEntry b j u e).2.rest (v, z) = (onEntry b j u e).2.rest (v, z') := by
  unfold onEntry
  cases J.R.blocks b <;> rfl
/-- The part of the tested wire in a slot, with no fold. -/
def slotValue (s : X.R.Slot) : J.Y.Λ := ∑ k ∈ range 2816, (startOn b u v).X s k * (startOn b u v).Y s k - (startOn b u v).Z s
omit [Fintype X.R.Slot] in
theorem slotValue_out (ok : J.R.Ok) {s : X.R.Slot} (hs : s ∉ J.R.zone b) : slotValue b u v s = 0 := by
  simp only [slotValue, start_X_out u v ok hs, start_Z_out u v ok hs, zero_mul, sum_const_zero, sub_zero]
omit [Fintype X.R.Slot] in
/-- The inner form of a slot of the batch. -/
theorem eval_slot {s : X.R.Slot} (hs : s ∈ J.R.zone b) : (Row.spread ⟨⟨[], fun v => -(startOn b u v).Z s⟩,
    fun g v => let y := placeOf J b g; if g < #(J.R.zone b) * 2816 ∧ y.1 = s then (startOn b u v).X s y.2 else 0⟩ (keyPlaces J b)).eval v = slotValue b u v s := by
  rw [eval_keys b u _ (fun t k => if t = s then (startOn b u v).X s k else 0) v fun _ h => if_congr (and_iff_right h) rfl rfl,
    sum_eq_single_of_mem s hs fun t _ ne => by simp only [if_neg ne, zero_mul, sum_const_zero]]
  simp only [if_true, Quad.eval, List.map_nil, List.sum_nil, zero_add, slotValue, sub_eq_add_neg]

/-- With folds, both rows have one value. -/
theorem tally_folded (ok : J.R.Ok) {l : List ℕ} (hl : J.R.blocks b = some l) (z z' : ℕ → J.Y.Λ) :
    (onTally b j u e).2.toQuad.eval (v, z) = (onEntry b j u e).2.eval (v, z') := by
  rw [Quad.eval, Quad.eval, ← rest_entry b j u e v z z']
  simp only [onTally, hl]
  congr 1
  simp only [onEntry, hl, List.map_append, List.sum_append, List.map_flatMap, sum_flatMap, List.map_map, comp_def, sum_map_toList, Fintype.sum_option, sum_add_distrib]
  rw [add_comm]
  congr 1
  · refine sum_subset (subset_univ _) fun s _ hs => ?_
    rw [mem_insert, not_or] at hs
    simp only [Triple.tested, opened_out b u hs.2, folded_Z_out u v ok hs.2 hs.1, map_zero, zero_mul, sub_zero, mul_zero]
  · rw [← sum_subset (subset_univ (J.R.zone b)) fun s _ hs => sum_eq_zero fun t _ => ?_]
    · refine sum_congr rfl fun s _ => Eq.symm ?_
      rw [Fintype.sum_eq_single s fun t ne => ?_]
      simp only [Triple.tested, if_neg ne.symm, mul_zero]
    · simp only [Triple.tested, opened_out b u hs, folded_X_out u v ok hs, map_zero, sub_zero, ite_self, mul_zero]
/-- With no fold, both rows have one value on true inputs. -/
theorem tally_flat (ok : J.R.Ok) (hl : J.R.blocks b = none) (z z' : ℕ → J.Y.Λ)
    (hz : ∀ i (hi : i < (onTally b j u e).1.length), z i = ((onTally b j u e).1[i].spread (keyPlaces J b)).eval v)
    (hz' : ∀ i (hi : i < (onEntry b j u e).1.length), z' i = (onEntry b j u e).1[i].eval v) :
    (onTally b j u e).2.toQuad.eval (v, z) = (onEntry b j u e).2.eval (v, z') := by
  rw [Quad.eval, Quad.eval, ← rest_entry b j u e v z z']
  simp only [onTally, onEntry, hl, List.length_map, List.getElem_map] at hz hz' ⊢
  congr 1
  simp only [List.map_map, comp_def]
  rw [sum_zipIdx _ (fun s i => weightAt b j s * v (.inr (.blind b u.name none s)) * z i)
      (fun s => weightAt b j s * v (.inr (.blind b u.name none s)) * slotValue b u v s) fun i hi => ?_,
    sum_zipIdx _ (fun s i => weightAt b j s * v (.inr (.blind b u.name none s)) * z' i)
      (fun s => weightAt b j s * v (.inr (.blind b u.name none s)) * slotValue b u v s) fun i hi => ?_, sum_map_toList, sum_map_toList]
  · exact sum_subset (subset_univ _) fun s _ hs => by rw [slotValue_out b u v ok hs, mul_zero]
  · rw [hz' i hi]
    simp only [Quad.eval, List.map_map, comp_def, sum_range', slotValue, sub_eq_add_neg]
  · rw [hz i hi, eval_slot b u v (mem_toList.1 (List.getElem_mem hi))]
/-- **The row for the entry has the value of the row for single elements,** both on true inputs. -/
theorem eval_tally (ok : J.R.Ok) (z z' : ℕ → J.Y.Λ)
    (hz : ∀ i (hi : i < (onTally b j u e).1.length), z i = ((onTally b j u e).1[i].spread (keyPlaces J b)).eval v)
    (hz' : ∀ i (hi : i < (onEntry b j u e).1.length), z' i = (onEntry b j u e).1[i].eval v) :
    ((onTally b j u e).2.spread ((keyPlaces J b).map (· ∘ Prod.fst))).eval (v, z) = (onEntry b j u e).2.eval (v, z') := by
  have alone : (onTally b j u e).2 = ⟨(onTally b j u e).2.toQuad, 0⟩ := by
    unfold onTally
    cases J.R.blocks b <;> rfl
  rw [alone, eval_alone]
  cases hl : J.R.blocks b with
  | none => exact tally_flat b j u e v ok hl z z' hz hz'
  | some l => exact tally_folded b j u e v ok hl z z'
/-- The row for the entry reads the inputs of its inner forms alone. -/
theorem eval_tally_inputs (z z' : ℕ → J.Y.Λ) (hz : ∀ i (hi : i < (onEntry b j u e).1.length), z i = (onEntry b j u e).1[i].eval v)
    (hz' : ∀ i (hi : i < (onEntry b j u e).1.length), z' i = (onEntry b j u e).1[i].eval v) : (onEntry b j u e).2.eval (v, z) = (onEntry b j u e).2.eval (v, z') := by
  rw [Quad.eval, Quad.eval, ← rest_entry b j u e v z z']
  congr 2
  cases hl : J.R.blocks b with
  | some l => simp only [onEntry, hl, List.map_flatMap, List.map_map, comp_def]
  | none =>
    simp only [onEntry, hl, List.length_map, List.map_map, comp_def] at hz hz' ⊢
    refine List.map_congr_left fun y hy => ?_
    have lt := List.snd_lt_of_mem_zipIdx hy
    rw [add_zero] at lt
    rw [hz _ lt, hz' _ lt]

end RobustTables.Knots.Values
