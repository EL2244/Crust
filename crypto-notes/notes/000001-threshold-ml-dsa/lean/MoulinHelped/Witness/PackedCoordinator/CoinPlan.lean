import MoulinHelped.Proof.Packed.StopPlan
import MoulinHelped.Witness.PackedCoordinator.ShowMoved
open MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Coin
open Classical Finset MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Packed.CoordinatorWitness.Show
variable {G : Setup}

def HoldsShift : Prop := ∀ (G : Setup) (t : Task G) (shift : Vals →ₗ[Twin] Table G), Ok t → Halt.KeptShift t shift →
  Halt.BlindFly → ∀ (r : ℕ → Broadcast G) T (δ : Party G → ℕ → Pair) v E, FieldsOk t r → Halt.Hidden t v E →
  ∀ b, ∀ j ∈ dealtTo t b, pointsOf t (Wit.oOf t r (T + shift E) δ) b j = Halt.moved t (pointsOf t (Wit.oOf t r T δ)) E b j
def RepliesShift : Prop := ∀ (G : Setup) (t : Task G) (shift : Vals →ₗ[Twin] Table G), Ok t → Halt.KeptShift t shift →
  Halt.BlindFly → ∀ (r : ℕ → Broadcast G) T (δ : Party G → ℕ → Pair) (i : Party G) Δ v E, FieldsOk t r → Halt.Hidden t v E →
  Goes t (γM t r T δ i Δ) (10 + Stop.place v) →
  ∀ e ≤ 11 + Stop.place v, γM t r (T + shift E) δ i Δ e = γM t r T δ i Δ e
end MoulinHelped.Packed.CoordinatorWitness.Coin
