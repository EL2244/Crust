import MoulinTables.Witness.Engine.Row
import MoulinTables.Proof.Engine.Rules
import SeedEngine.MoreRings.Main

/-! # Frazil's program under the engine's figure

The setting has two further rings and no modulus of ties. -/
noncomputable section
namespace MoulinTables.Run.Witness
open Common Finset SeedEngine SeedEngine.Setting Frame MoulinTables.Witness

/-- **The program on the row 17 of 25 meets the premises of `SeedEngine.MoreRings.AtSize`,** and its bound holds. It misses the premises on sizes and on
rings of `SeedEngine.AtSize` and `AtSizePaired`. -/
theorem two_rings (g : Gates) : ∃ F : Frame large, F.most = 128 ∧ ∀ (C : Finset large.Party) (C' : Sets large.Party large.f), C ⊆ C'.1 →
    ∀ read, ∃ layout, let X := Rules.profile (F := F) (C := C) (C' := C') ⟨layout, read⟩
      (F.setting C C').Ok ∧ X.Ok Frame.matching ∧ (F.setting C C').Untied 256 ∧ (F.setting C C').FewRings 256 X.used ∧
      (∀ l, ¬ (F.setting C C').Sized l ∧ ¬ (F.setting C C').Paired l ∧ ¬ (F.setting C C').Rings l X.rowed) ∧
      ∀ (α : Type) (A : Prog (F.setting C C').Call (Call.Ans _) α) (N : SeedEngine.Setting.Counts), N.Bound A → N.Capped X →
        statDist ((real X).law A) ((ideal X Frame.matching).law A) < 1 / 2 ^ 120 := by
  obtain ⟨F, -, z, -, -, all⟩ := joined_nine g
  refine ⟨F, z.most, fun C C' h read => ?_⟩
  obtain ⟨layout, J, -⟩ := all C C' h read
  have ok := setting_ok F J.sets.1 h
  have good := (programGood _ F C C' _ J.frame J.rules).1
  have untied : (F.setting C C').Untied 256 := ⟨(SeedEngine.fieldResidues _ _ F.K ok.field).trans (by convert z.fields.1),
    inferInstanceAs (IsEmpty Empty), z.hash.1, z.hash.2⟩
  have few : (F.setting C C').FewRings 256 univ := ⟨.inl rfl, fun r _ => by cases r; exacts [z.fields.2.1.ge, z.fields.2.2.2.ge],
    (card_le_univ _).trans (by decide : Fintype.card Bool ≤ 8)⟩
  exact ⟨layout, ok, good, untied, few, fun l => ⟨fun s => s.odd.choose.elim, fun s => s.odd.choose.elim,
    fun r => Bool.false_ne_true ((r.2 true (mem_univ _)).2 false (mem_univ _))⟩, MoreRings.atSize _ ok _ _ good 256 (.inr (.inr untied)) few⟩

end MoulinTables.Run.Witness
