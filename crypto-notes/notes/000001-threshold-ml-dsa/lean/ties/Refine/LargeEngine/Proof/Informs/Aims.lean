import Refine.LargeEngine.Proof.Informs.Frames
/-! # The rows that aim the slots fix the unknowns -/
noncomputable section
namespace Refine.LargeEngine.Proof.Informs
open Finset Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.points (Terms)
open large_engine.supply (Kind)
variable {σ ρ : Ring} {t : Terms} {κ : Kind} {j : ℕ}

theorem coord_partAt (u : Unknown σ) (s c : ℕ) :
    (((u.map fun x => if x.1 = s then coord σ x.2 c else 0).sum : ℤ) : ZMod (pub σ)) = coord σ (partAt u s) c := by
  induction u with
  | nil => simp [partAt, coord_zero]
  | cons x u ih =>
    rw [partAt, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, coord_add, Int.cast_add, ih, partAt]
    split <;> simp [coord_zero]
/-- The coordinates of the first slots fix the unknowns. -/
theorem fixes_slots (p : Prime σ) (pos : 0 < t.slots.val) (gate : κ ≠ .Gate) (trace : κ = .Wire .OneTrace → σ ≠ .Q) {l : List ℕ}
    (sub : ∀ s < reach t κ, s < (aimMap t σ κ j).cols → ∀ c < coords σ, s * coords σ + c ∈ l) :
    Fixes (pub σ) (aimMap t σ κ j).cols (aimMap t σ κ j).val l := by
  refine fun a ha => held_unknowns p pos gate trace _ a fun s hs hd => point_ext fun c hc => ?_
  rw [coord_zero_mod, ← ha _ (sub s hs hd c hc), slotSum, coord_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [aimMap, block_div _ hc, block_mod _ hc, coord_partAt, coord_scale, mul_comm]
theorem aimRow_inside {r : ℕ} (h : r < (aimMap t ρ κ j).rows) : aimRow t ρ κ j r = (aimMap t ρ κ j).val r := funext fun _ => if_pos h
theorem aims_of {l : List ℕ} (e : aimedAt t ρ κ j = l) (len : l.length = (aimMap t ρ κ j).cols) (inside : ∀ r ∈ l, r < (aimMap t ρ κ j).rows ∨ κ = .Gate)
    (fix : Fixes (size (primeOf ρ)) (aimMap t ρ κ j).cols (aimRow t ρ κ j) l) : Aims t ρ κ j := by
  refine ⟨e ▸ len, unit_lifts ρ (unit_of_fixes ?_)⟩
  have := (fix.places 0).congr (row' := (aimSquare t ρ κ j).val) fun i hi u _ => by
    have lt := List.mem_range.1 hi
    simp only [aimSquare, e]
    rw [if_pos (inside _ (List.getD_eq_getElem _ 0 lt ▸ List.getElem_mem lt))]
  rwa [len] at this

theorem aims_bits (v : Valid t) (h : ρ ≠ .Q) (use : InUse t ρ κ) : Aims t ρ κ j := by
  have two : size (primeOf ρ) = 2 := by rw [prime_eq h]; rfl
  have e : aimedAt t ρ κ j = _ := if_neg h
  by_cases gate : κ = .Gate
  · have fix : Fixes 2 (aimMap t ρ κ j).cols (aimRow t ρ κ j) (List.range ((aimMap t ρ κ j).rows + (aimMap t ρ κ j).cols)) :=
      fixes_of_units fun k hk => ⟨(aimMap t ρ κ j).rows + k, by simpa using hk, fun u => by simp [aimRow, eq_comm]⟩
    exact aims_of e fix.taken.1 (fun _ _ => .inr gate) (two ▸ fix.taken.2)
  · obtain ⟨rows, cols, val⟩ := aimMap_bit h t κ j
    have le := reach_le use
    have fix : Fixes 2 (aimMap t ρ κ j).cols (aimRow t ρ κ j) (List.range (aimMap t ρ κ j).rows) := by
      have := fixes_slots (σ := .Bit) (j := j) (.inl rfl) v.slots.1 gate (fun _ => by simp) (l := List.range (aimMap t .Bit κ j).rows)
        fun s hs _ c hc => List.mem_range.2 (show _ < slotsOf t κ * coords .Bit by nlinarith)
      rw [rows, cols] at this
      exact this.congr fun r hr u _ => by rw [aimRow_inside (List.mem_range.1 hr), val]
    rw [List.range_add, independentOf_append fix.taken.1] at e
    exact aims_of e fix.taken.1 (fun r hr => .inl (List.mem_range.1 ((independentOf_sublist _).subset hr))) (two ▸ fix.taken.2)

theorem aim_Q (y : Pt .Q) : aim .Q y = y := by simpa [aim, outAt, lanes, coords, laneOut, laneIn] using (eq_coord_Q y).symm
theorem unit_weight (v : Valid t) (hj : j < t.n.val) : IsUnit (weightAt (pointsOf t ρ) (slotAt ρ 0) j) := by
  have at' {k : ℕ} (hk : k < t.n.val) : (pointsOf t ρ).getD k 0 = pointAt t ρ k := by simp [pointsOf, hk]
  refine IsUnit.prod_iff.2 fun k hk => ?_
  have lt : k < t.n.val := by simpa [pointsOf] using (mem_erase.1 hk).2
  rw [at' lt, at' hj]
  exact (unit_slot_point ρ v (by have := v.slots; omega) lt).mul (unit_points ρ v hj lt (mem_erase.1 hk).1.symm).ringInverse
theorem aims_Q (v : Valid t) (use : InUse t .Q κ) (hj : j < t.n.val) : Aims t .Q κ j := by
  have e : aimedAt t .Q κ j = _ := if_pos rfl
  have inside : ∀ r ∈ List.range (aimMap t .Q κ j).cols, r < (aimMap t .Q κ j).rows := fun r hr =>
    ((List.mem_range.1 hr).trans_le ((count_Q v.slots.1 κ _).1.trans (reach_le use))).trans_eq (mul_one _).symm
  refine aims_of e List.length_range (fun r hr => .inl (inside r hr)) (Fixes.congr ?_ fun r hr u _ => by rw [aimRow_inside (inside r hr)])
  by_cases gate : κ = .Gate
  · subst gate
    have one : (aimMap t .Q .Gate j).cols = 1 := by simp [aimMap, unknowns, coords]
    have val : ((aimMap t .Q .Gate j).val 0 0 : ZMod (pub .Q)) = coord .Q (weightAt (pointsOf t .Q) (slotAt .Q 0) j) 0 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt v.slots.1)
      simp [aimMap, unknowns, coords, aim_Q, weightsOf, slotsAt, hm, List.range_succ_eq_map, Function.comp_def]
    have ne : ((aimMap t .Q .Gate j).val 0 0 : ZMod q) ≠ 0 := fun z => (unit_weight (ρ := .Q) v hj).ne_zero <| by
      rw [eq_coord_Q (weightAt ..), cast_congr (b := 0) (val.symm.trans (z.trans Int.cast_zero.symm)), Int.cast_zero]
    rw [one]
    intro a ha u hu
    obtain rfl : u = 0 := by omega
    have := ha 0 (by simp)
    rw [sum_range_one] at this
    exact (mul_eq_zero (M₀ := ZMod q)).1 this |>.resolve_left ne
  · refine fixes_slots (σ := .Q) (.inr rfl) v.slots.1 gate (trace_bits use) fun s _ hd c hc => ?_
    simpa [coords, Nat.lt_one_iff.1 hc] using hd

end Refine.LargeEngine.Proof.Informs
