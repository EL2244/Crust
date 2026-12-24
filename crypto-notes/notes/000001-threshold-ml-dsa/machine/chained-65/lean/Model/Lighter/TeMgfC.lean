import Model.Lighter.PoCert65a
import Model.Lighter.PoCert65b
import Model.Lighter.PoCert65pa
import Model.Lighter.PoCert65pb
import Model.Lighter.PoCert87a
import Model.Lighter.PoCert87b
import Model.Lighter.PoCert44a
import Model.Lighter.PoCert44b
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
theorem mc44_1 : mgfL row44.p1 row44.L gam44 Po.m44a := by decide +kernel
theorem mc44_2 : mgfL row44.p2 row44.L gam44 Po.m44b := by decide +kernel
theorem mc65_1 : mgfL row65.p1 row65.L gam65 Po.m65a := by decide +kernel
theorem mc65_2 : mgfL row65.p2 row65.L gam65 Po.m65b := by decide +kernel
theorem mc87_1 : mgfL row87.p1 row87.L gam87 Po.m87a := by decide +kernel
theorem mc87_2 : mgfL row87.p2 row87.L gam87 Po.m87b := by decide +kernel
theorem mc65p_1 : mgfL row65p.p1 row65p.L gam65p Po.m65pa := by decide +kernel
theorem mc65p_2 : mgfL row65p.p2 row65p.L gam65p Po.m65pb := by decide +kernel
end Lighter.Te
