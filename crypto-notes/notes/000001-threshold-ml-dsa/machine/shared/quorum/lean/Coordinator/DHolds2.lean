import Coordinator.Pit
/-! Further claims on the specification: the end at the good processes, and fewer waves without false holders. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-- No phase with the number of the request is open at the process. -/
def PhaseOver (s : Sheet) (x : Option SP) : Prop := ∀ Q, x = some Q → ∀ φ ∈ Q.phases, phNo φ.I = phNo s.I → φ.over = true
def Holds2 : Prop := ∀ o U s hon X P b (l : List Move), Base o U s hon P b →
  let t := l.foldl (Pit.move o U s hon X) (.start s P); Calm o U s hon P t.D → X.Nodup → t.kept = true →
  (∀ i ∈ X, i ∈ s.S ∧ hon i ∧ t.queue i = []) → (t.told.getD 2 0 ≠ 0 → ∀ i ∈ X, PhaseOver s (t.P i)) ∧
  (WideS s X → (s.S ⊆ X → 4 ≤ t.full → t.told.getD 2 0 ≠ 0) ∧ ((∀ i ∈ s.S, hon i) → 5 ≤ t.full → t.told.getD 1 0 ≠ 0 ∧
    (back s.I (t.told.headD 0) = [] ∨ ∀ k, k < s.S.length → s.at k ∈ X → t.told.getD (388 + k) 0 ≠ 0)))
end Threshold.Moulin.Out
