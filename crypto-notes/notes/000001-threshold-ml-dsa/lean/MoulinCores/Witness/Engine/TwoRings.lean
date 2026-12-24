import MoulinCores.Witness.Engine.Nine
import MoulinCores.Proof.Engine.Rules
import SeedEngine.MoreRings.Main

/-! # Serac's programs under the engine's figure

The three programs test values modulo `2^17` and `2^41` in two further rings. -/
noncomputable section
namespace MoulinCores.Run.Witness
open Common Finset SeedEngine SeedEngine.Setting Frame

/-- **The programs on the row 17 of 25 meet the premises of `SeedEngine.MoreRings.AtSize`,** and its bound holds. They miss the premise on rings of
`SeedEngine.AtSize`. -/
theorem two_rings : ∃ F : Frame seventeen, F.most = 128 ∧ ∀ (C : Finset seventeen.Party) (C' : Sets seventeen.Party seventeen.f), C ⊆ C'.1 →
    ∀ read, ∃ layout, let X := Rules.profile (F := F) (C := C) (C' := C') ⟨layout, read⟩; let M := Rules.matching (F := F) (C := C) (C' := C') ⟨layout, read⟩
      (F.setting C C').Ok ∧ X.Ok M ∧ (F.setting C C').Sized 256 ∧ (F.setting C C').FewRings 256 X.used ∧ (∀ l, ¬ (F.setting C C').Rings l X.rowed) ∧
      ∀ (α : Type) (A : Prog (F.setting C C').Call (Call.Ans _) α) (N : SeedEngine.Setting.Counts), N.Bound A → N.Capped X →
        statDist ((real X).law A) ((ideal X M).law A) < 1 / 2 ^ 120 := by
  obtain ⟨F, most, -, -, -, -, -, all⟩ := joined_nine
  refine ⟨F, most, fun C C' h read => ?_⟩
  obtain ⟨sized, more, met⟩ := all C C' h
  obtain ⟨layout, J, -⟩ := met read
  have good := (programsGood _ F C C' _ J.profile J.frame J.rules h).1
  have few : (F.setting C C').FewRings 256 univ :=
    ⟨.inl rfl, fun r _ => (more r).ge, (card_le_univ _).trans (by decide : Fintype.card Bool ≤ 8)⟩
  refine ⟨layout, J.setting, good, sized, few, fun l r => ?_, MoreRings.atSize _ J.setting _ _ good 256 (.inl sized) few⟩
  exact Bool.false_ne_true ((r.2 true (by simp [Rules.profile])).2 false (by simp [Rules.profile]))

end MoulinCores.Run.Witness
