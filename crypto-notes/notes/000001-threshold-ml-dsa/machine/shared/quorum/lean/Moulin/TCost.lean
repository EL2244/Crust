import Moulin.JBudget
/-! The budgets of one step of the reduction. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com}
theorem cost_le (hR : Refines code room Rep) (e : Entry) : ∃ n, n ≤ 2 ^ 31 ∧ (code e).cost = some n := hR.cost_le e
theorem red_costs (hR : Refines code room Rep) (U : Setup) (E : Env) (pad : Orc.Pad) (s : Shadow) (c : Cmd XQ) :
    let T := red code room W U E pad s c
    T.Budget RCmd.isHash (1 * c.isXof + 2 ^ 31 * c.isCall) ∧ T.Budget RCmd.isRo (1 * c.isXof + 2 ^ 31 * c.isCall) ∧
      T.Budget RCmd.isMsg (0 * c.isXof + 2 * c.isCall) ∧ T.Budget RCmd.isKeyed (0 * c.isXof + 1 * c.isCall) := by
  have z := Nat.le_refl 0
  have o := Nat.le_refl 1
  have zo := Nat.zero_le 1
  have key := fun {f a m} (h : Costs f a m) => red_budget h code room W U _ hR.cost E pad s c
  exact ⟨(key (a := 1) (m := 0) ⟨fun _ => o, fun _ => zo, fun _ => z, fun _ _ => z, fun _ _ _ _ _ _ _ => z, fun _ => z,
      fun _ _ _ _ _ _ _ => (cmds_cost ..).1, fun _ _ _ => z⟩).mono (by simp),
    (key (a := 1) (m := 0) ⟨fun _ => zo, fun _ => o, fun _ => z, fun _ _ => z, fun _ _ _ _ _ _ _ => z, fun _ => z,
      fun _ _ _ _ _ _ _ => (cmds_cost ..).2.1, fun _ _ _ => z⟩).mono (by simp),
    (key (a := 0) (m := 2) ⟨fun _ => z, fun _ => z, fun _ => Nat.le_succ 1, fun _ _ => Nat.le_succ 1, fun _ _ _ _ _ _ _ => Nat.le_refl 2,
      fun _ => Nat.le_succ 1, fun _ _ _ _ _ _ _ => (cmds_cost ..).2.2.1, fun _ _ _ => Nat.le_succ 1⟩).mono (by simp),
    (key (a := 0) (m := 1) ⟨fun _ => z, fun _ => z, fun _ => zo, fun _ _ => zo, fun _ _ _ _ _ _ _ => o, fun _ => o,
      fun _ _ _ _ _ _ _ => (cmds_cost ..).2.2.2, fun _ _ _ => zo⟩).mono (by simp)⟩
end Threshold.Moulin
