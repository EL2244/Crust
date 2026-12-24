import Freshet.Statement.Bounds
/-! # Gains of dimension: monotone, and a chain rule -/
open Finset
namespace Freshet.Bounds
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem gain_mono_right {A X Y : Submodule F V} (h : X ≤ Y) : gain A Y ≤ gain A X := by
  unfold gain
  have e := Submodule.finrank_sup_add_finrank_inf_eq (A ⊔ X) Y
  have h1 : A ⊔ X ⊔ Y = A ⊔ Y := by rw [sup_assoc, sup_eq_right.mpr h]
  have h2 : Module.finrank F ↥X ≤ Module.finrank F ↥((A ⊔ X) ⊓ Y) :=
    Submodule.finrank_mono (le_inf le_sup_right h)
  have h3 : Module.finrank F ↥Y ≤ Module.finrank F ↥(A ⊔ Y) := Submodule.finrank_mono le_sup_right
  have h4 : Module.finrank F ↥X ≤ Module.finrank F ↥(A ⊔ X) := Submodule.finrank_mono le_sup_right
  rw [h1] at e
  omega

theorem gain_le_of_le {A B X : Submodule F V} (h : B ≤ A ⊔ X) : gain B X ≤ gain A X := by
  unfold gain
  have : Module.finrank F ↥(B ⊔ X) ≤ Module.finrank F ↥(A ⊔ X) :=
    Submodule.finrank_mono (sup_le h le_sup_right)
  omega

theorem gain_sup (A B X : Submodule F V) : gain (A ⊔ B) X = gain A X + gain B (X ⊔ A) := by
  unfold gain
  rw [show A ⊔ B ⊔ X = B ⊔ (A ⊔ X) by rw [sup_comm A B, sup_assoc], show X ⊔ A = A ⊔ X from sup_comm _ _]
  have h1 : Module.finrank F ↥X ≤ Module.finrank F ↥(A ⊔ X) := Submodule.finrank_mono le_sup_right
  have h2 : Module.finrank F ↥(A ⊔ X) ≤ Module.finrank F ↥(B ⊔ (A ⊔ X)) := Submodule.finrank_mono le_sup_right
  omega

end Freshet.Bounds
