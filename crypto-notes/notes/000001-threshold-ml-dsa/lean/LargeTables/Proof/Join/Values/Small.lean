import LargeTables.Proof.Join.Values.Defs

/-! # Three small facts: the comparison, turns modulo q, and the lane of residues -/
noncomputable section
namespace LargeTables.Run.Over
open Common Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinCores.Circuits (Bit number)
variable {p : Profile} {F : Frame p}

theorem compare_le' {R Y y D : ℕ} (hR : R < 2 ^ 64) (hY : Y < 2 ^ 63) (hy : y < 2 ^ 63) (h0 : 0 < y) (hD : D = (R + Y) % 2 ^ 64) (top : D ≠ 2 ^ 64 - 1) :
    ((if R < (D + 1) % 2 ^ 64 then 1 else 0) + (if R < (D + 2 ^ 64 - y) % 2 ^ 64 then 1 else 0) + if D < y then 1 else 0 : Bit) = if Y ≤ y then 1 else 0 := by
  norm_num at hR hY hy hD top ⊢
  split_ifs <;> first | decide | (exfalso; omega)
theorem modq_rot' {n : ℕ} (g : ZMod 512) (v : Vec n ℤ) : modq (rot g v) = rot g (modq v) := by
  funext i
  simp only [modq, rot, scale, ringMul]
  push_cast
  rfl
theorem inn_res (ok : F.Ok) (y : F.res.P) : ∃ x, F.res.inn x = y := by
  refine ⟨fun _ => ((F.toQ y).val : ℕ), F.toQ.injective ?_⟩
  rw [ok.residues.2.1]
  have h : (F.toQ y).val < F.res.N := by rw [ok.residues.1]; exact ZMod.val_lt _
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h, ZMod.natCast_zmod_val]
theorem toQ_out' (ok : F.Ok) (y : F.res.P) : F.toQ y = (F.res.out y F.only).val := by
  obtain ⟨x, rfl⟩ := inn_res ok y
  rw [Ring.out_inn, ok.residues.2.1]
/-- Residues have one lane. -/
theorem lane_only (ok : F.Ok) (b : F.res.Lane) : b = F.only := by
  by_contra h
  have h1 := ok.residues.2.1 (Pi.single b 1)
  rw [Pi.single_eq_of_ne (Ne.symm h), ZMod.val_zero, Nat.cast_zero, map_eq_zero_iff _ F.toQ.injective] at h1
  have h2 := congrFun (F.res.out_inn (Pi.single b 1)) b
  rw [h1, map_zero, Pi.single_eq_same] at h2
  have h3 : Fact (1 < F.res.N) := ⟨by rw [ok.residues.1]; decide⟩
  exact zero_ne_one h2

end LargeTables.Run.Over
