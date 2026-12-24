import Refine.Rime.Statement.Bound
import Refine.Rime.Proof.Wire
import Refine.Rime.Proof.Served
import Rime.Main
/-! # The model's bound passes to the code -/
noncomputable section
namespace Rime.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Common
theorem bounded_of (h : Carries) : Bounded := fun φ ρ hρ κ code hc U i k pre weak w cap A qH qM calls sends =>
  have c := fun least => h φ ρ hρ κ code hc k least weak w A
  have q := (c True).2.2.2.1 qH calls
  have m := (c True).2.2.2.2 qM sends
  ⟨fun δ d up => have b := unforgeable.1 ρ (served_rows hρ) _ U i _ k δ d pre cap up weak _ qH _ q m
      ⟨(c True).1.trans b.1, (c False).1.trans b.2⟩,
    have b := unforgeable.2.1 ρ (served_rows hρ) _ U i _ k pre cap weak _ qH _ q m
    ⟨(c True).1.trans b.1, (c False).1.trans b.2⟩⟩
set_option maxRecDepth 20000 in
/-- The premises on the wire hold for all functions. -/
theorem premises (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (U i) (k : Model.Counts) (h1 : κ.h ∉ κ.C) (h2 : κ.C ⊆ U.1) (h3 : dealer U = some i)
    (h4 : ∀ y c m r s, φ.sign y c m r = some s → φ.verify (φ.pub y) c m s)
    (h5 : k.qRun ≤ κ.qRun ∧ k.qG ≤ κ.qG ∧ 2 * k.qOff + 1 ≤ κ.qOff ∧ k.qC ≤ κ.qC ∧ k.qS ≤ κ.qS) (h6 : κ.qRun ≤ 2 ^ 256) :
    Premises (W := φ.world κ) U i (wire φ κ) k :=
  have i {n : ℕ} : Function.Injective (B.bytes (n := n)) := fun _ _ => inj_B.1
  { honest := h1, covers := h2, deals := h3, sound := h4, form := by show pre = _ ∨ pre = _; unfold pre; split <;> simp, counts := h5, runs := h6
    encodes := ⟨⟨i (n := 2592), i (n := 1568), i (n := 1568)⟩, length_B (n := 2592), length_B (n := 1568), length_B (n := 1568)⟩ }
omit [Form] in
theorem optioned : Optioned := fun m b _ ρ _ => by
  cases m <;> cases b <;> by_cases d : ρ.dist = .uniform <;> simp [wire, Fewer.option, suite, attempts, pre, d]
end Rime.Tie
