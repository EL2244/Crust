import LargeTables.Statement.Programs.Joined
import LargeTables.Proof.Join.Values

/-! # Controls on values: lifts, and the tests of key generation -/
noncomputable section
namespace LargeTables.Witness.Controls
open Common Finset Function Classical LargeTables.Setting LargeTables.Run Frame
open MoulinCores.Circuits (Bit)

/-- **Control.** A lift modulo 2 inside the ring modulo 4. Both rows hold, and the lifted value is a bit only after the factor 2: it is 2 where the parity is 0. -/
theorem lift_needs_factor : ∃ ϱ ϱ₁ ι : ZMod 4, 2 * ((ϱ₁ - ϱ) * (ϱ₁ + ϱ + 1)) = 0 ∧ 2 * (ι * (1 + 2 * ϱ₁) + 1) = 0 ∧ (ϱ + ϱ₁).val % 2 = 0 ∧ ι * (ϱ - ϱ₁) = 2 :=
  ⟨2, 0, 1, by decide⟩
/-- **Control.** With no row for ι, the coordinator turns the bit 1 into any value: the row of the square holds for each ι. -/
theorem lift_needs_inverse (a : ZMod (2 ^ 17)) : ∃ ϱ ϱ₁ ι : ZMod (2 ^ 17), (ϱ₁ - ϱ) * (ϱ₁ + ϱ + 1) = 0 ∧ (ϱ + ϱ₁).val % 2 = 1 ∧ ι * (ϱ - ϱ₁) = a :=
  ⟨0, -1, a, by ring, by decide, by ring⟩
/-- **Control.** At D = 2^64 - 1 the comparison fails both ways: a value under the cap is refused, and each value over it passes. -/
theorem top_breaks_comparison (i : Bool) : let D := 2 ^ 64 - 1
    let b (R : ℕ) : Bit := (if R < (D + 1) % 2 ^ 64 then 1 else 0) + (if R < (D + 2 ^ 64 - cap i) % 2 ^ 64 then 1 else 0) + if D < cap i then 1 else 0
    b D = 0 ∧ ∀ Y, cap i < Y → Y ≤ D → b (D - Y) = 1 := by
  have c : 0 < cap i ∧ cap i < 2 ^ 63 := by cases i <;> simp [cap]
  refine ⟨?_, fun Y h h' => ?_⟩ <;> dsimp only
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]; rfl

variable {p : Profile} {F : Frame p}
/-- **Control.** With the weights zero, list 2 reads neither form of the key, so the tie passes on any copy modulo q. -/
theorem zero_weights_blind (o₁ o₁' o₂ o₂' : F.setting.Outs) (h₁ : ∀ k, o₁ .long (.m k) = o₁' .long (.m k) ∧ o₁ .res (.m k) = o₁' .res (.m k))
    (h₂ : o₂ .bit = o₂' .bit) : secondList o₁ o₂ 0 = secondList o₁' o₂' 0 := by
  have : point o₂ .bit = point o₂' .bit := funext fun x => by rw [point, point, h₂]
  simp [secondList, this, point, h₁, funext_iff]
/-- **Control.** A shift of the mask r modulo q alone moves the copy s' away from s, by just this shift. Only the tie test sees it. -/
theorem shift_moves_copy (ok : F.Ok) (g o L) {w w' : F.setting.Vals} (hw : ((F.secondBatch g o).program L).Begins w) (hw' : ((F.secondBatch g o).program L).Begins w')
    (e : Entry) (δ : F.res.P) (h : let a := F.keyAt e; w'.1 .res (.r a.1 a.2.2) a.2.1 = w.1 .res (.r a.1 a.2.2) a.2.1 + δ) (s) :
    (((F.secondBatch g o).program L).last w').1 .res (.copy e) s = (((F.secondBatch g o).program L).last w).1 .res (.copy e) s - δ := by
  rw [Over.second_copy ok hw', Over.second_copy ok hw]
  simp only [Over.copyOf, h, map_add, map_sub, RingEquiv.symm_apply_apply]; ring

end LargeTables.Witness.Controls
