import Ogive.Proof.Plan.Attempt
/-! # Values name the points of the grid -/
noncomputable section
namespace Ogive
open Classical Function Common
namespace Row
variable {ρ : Row}

theorem span_cells (h : ρ.L = 0) : ρ.span = q := if_pos h
theorem span_grid (h : ρ.L ≠ 0) : ρ.span = 16 * ρ.L := if_neg h
theorem card_value (ρ : Row) : Fintype.card ρ.Value = ρ.span ^ 1536 := by simp [Value, ZMod.card]
theorem step_mul_L (h : ρ.L ∣ 523776) : ρ.step * ρ.L = 523776 := Nat.div_mul_cancel h
theorem step_pos (h : ρ.L ∣ 523776) : 0 < ρ.step := Nat.pos_of_ne_zero fun z => by simpa [z] using step_mul_L h
theorem point_lt (h0 : ρ.L ≠ 0) (h : ρ.L ∣ 523776) (v : ρ.Value) (p) : (v p).val * ρ.step < q - 1 := by
  have a := (v p).val_lt.trans_eq (span_grid h0); have := step_pos h
  calc _ < 16 * ρ.L * ρ.step := by gcongr
    _ = _ := by rw [mul_assoc, mul_comm ρ.L, step_mul_L h]; rfl
theorem val_point_grid (h0 : ρ.L ≠ 0) (h : ρ.L ∣ 523776) (v : ρ.Value) (p) : (ρ.point v p).val = (v p).val * ρ.step := by
  rw [point, if_neg h0]; exact ZMod.val_cast_of_lt ((point_lt h0 h v p).trans_le (Nat.sub_le _ _))
theorem value_cells (h : ρ.L = 0) (w : Vec 6 Fq) (p) : (ρ.value w p).val = (w p).val := by
  rw [value, if_pos h]; exact ZMod.val_cast_of_lt ((w p).val_lt.trans_eq (span_cells h).symm)
theorem Gridded.dvd (G : ρ.Gridded) (h : ρ.L ≠ 0) : ρ.L ∣ 523776 := (G.resolve_left h).1
end Row
open Row

theorem points : Points := fun ρ G => by
  by_cases h : ρ.L = 0
  · refine ⟨fun v => ⟨.inl h, funext fun p => ?_⟩, fun w _ => funext fun p => ?_⟩
    · rw [value, if_pos h, point, if_pos h, ZMod.val_cast_of_lt ((v p).val_lt.trans_eq (span_cells h)), ZMod.natCast_zmod_val]
    · rw [point, if_pos h, value_cells h, ZMod.natCast_zmod_val]
  · have d := G.dvd h
    refine ⟨fun v => ⟨.inr fun p => ?_, funext fun p => ?_⟩, fun w hw => funext fun p => ?_⟩
    · rw [RimeCapped.OnGrid, val_point_grid h d]; exact ⟨Dvd.intro_left _ rfl, point_lt h d v p⟩
    · rw [value, if_neg h, val_point_grid h d, Nat.mul_div_cancel _ (step_pos d), ZMod.natCast_zmod_val]
    · obtain ⟨⟨j, hj⟩, lt⟩ := hw.resolve_left h p
      have : j < ρ.span := by
        rw [span_grid h]
        exact lt_of_mul_lt_mul_left (a := ρ.step) (by rw [← hj, mul_left_comm, step_mul_L d]; exact lt) (Nat.zero_le _)
      rw [point, if_neg h, value, if_neg h, hj, Nat.mul_div_cancel_left _ (step_pos d), ZMod.val_cast_of_lt this, mul_comm, ← hj,
        ZMod.natCast_zmod_val]
/-- A vector is the point of v if and only if it lies on the grid and has the value v. -/
theorem Row.eq_point_iff {ρ : Row} (G : ρ.Gridded) {w : Vec 6 Fq} {v : ρ.Value} : w = ρ.point v ↔ ρ.OnGrid w ∧ ρ.value w = v :=
  ⟨fun e => e ▸ (points ρ G).1 v, fun e => e.2 ▸ ((points ρ G).2 w e.1).symm⟩
end Ogive
