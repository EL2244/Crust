import Block.Engine.Proof.SoundPlan
noncomputable section
namespace MoulinBlock.Engine.Sound
open Classical Finset
open scoped ENNReal
variable {G : Setup}

abbrev eight (D : Scene G) (r : Field G → O) : Scene G := { D with V := fun f => if f.step = 8 then r f else D.V f }
theorem answers_eight (D : Scene G) (r : Field G → O) (γ : O) (z : Part G → O) :
    Answers (eight D r) γ z ↔ Answers D γ z := Iff.rfl
theorem answers_of_T18 {D : Scene G} {γ : O} (h : D.E5 γ) (h16 : ∀ j i, In 16 (D.V (.z (.rk j i)))) :
    Answers D γ (D.answer γ) := ⟨fun j i => h16 j i, h⟩
end MoulinBlock.Engine.Sound
