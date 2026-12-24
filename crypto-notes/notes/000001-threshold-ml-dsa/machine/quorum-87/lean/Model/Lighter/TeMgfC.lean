import Model.Lighter.PoChk
import Model.Lighter.TeGam
import Model.Lighter.Rows
/-! Moments of entries against those of a Gaussian. -/
set_option maxRecDepth 100000
namespace Lighter.Te
open Sig Rej
def mgfL (p : Part) (L γ : Rat) (m : List Nat) : Prop :=
  let v := p.G * L / p.n
  0 ≤ γ ∧ (∀ j, j < 41 → ((m.getD j 0 : Nat) : Rat) ≤ ((1 + γ) * v) ^ j * (dfact j * 2 ^ p.signs : Nat)) ∧
    ((p.zb ^ 80 : Nat) : Rat) ≤ v ^ 40 * (dfact 40 : Nat) ∧ ((p.zb ^ 2 : Nat) : Rat) ≤ 81 * v
instance (p : Part) (L γ : Rat) (m : List Nat) : Decidable (mgfL p L γ m) := by unfold mgfL; infer_instance
end Lighter.Te
