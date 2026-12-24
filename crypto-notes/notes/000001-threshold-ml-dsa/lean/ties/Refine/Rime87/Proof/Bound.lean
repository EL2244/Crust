import Refine.Rime87.Statement.Bound
import Refine.Rime87.Proof.Wire
import Refine.Rime87.Proof.Served
import Rime.Mldsa87.Proof.Numbers
/-! # The model's bound passes to the code -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form] [Shown]
set_option linter.unusedSectionVars false
open Common
set_option maxRecDepth 20000 in
theorem wired (φ : Fns) {ρ : Row} (κ : Caps ρ.n) : Model.Wired (wire φ κ) :=
  have i {n : ℕ} : Function.Injective (B.bytes (n := n)) := fun _ _ => inj_B.1
  ⟨⟨i (n := 2592), i (n := 1568), i (n := 1568), length_B (n := 2592), length_B (n := 1568)⟩, length_B (n := 1568),
    by show pre = _ ∨ pre = _; unfold pre; split <;> simp⟩
theorem bounded_of (h : Carries) : Bounded := fun φ ρ hρ κ code hc U i k ⟨fit, under⟩ weak w cap A qH qM calls sends =>
  have c := fun least => h φ ρ hρ κ code hc k least weak w A
  have q := (c True).2.2.2.1 qH calls
  have m := (c True).2.2.2.2 qM sends
  ⟨fun δ d up => have b := Numbers.claims.1.1 ρ (served_rows hρ) _ U i fit cap δ d tests k weak qH _ _ _ _ up (.inl rfl) under (wired φ κ) q m
      ⟨(c True).1.trans b.1, (c False).1.trans b.2⟩,
    have b := Numbers.claims.2.1.1 ρ (served_rows hρ) _ U i fit cap tests k weak qH _ _ _ _ (.inl rfl) under (wired φ κ) q m
    ⟨(c True).1.trans b.1, (c False).1.trans b.2⟩⟩
theorem premises (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (U i) (k : Model.Counts) (h1 : κ.h ∉ κ.C) (h2 : κ.C ⊆ U.1) (h3 : dealer U = some i)
    (h4 : ∀ y c m r s, φ.sign y c m r = some s → φ.verify (φ.pub y) c m s)
    (h5 : k.qRun ≤ κ.qRun ∧ k.qG ≤ κ.qG ∧ 2 * k.qOff + 1 ≤ κ.qOff ∧ k.qC ≤ κ.qC ∧ k.qS ≤ κ.qS) (h6 : κ.qRun ≤ 2 ^ 256) :
    Premises φ κ U i k := ⟨⟨h1, h2, h3, h6, h4⟩, h5⟩
omit [Form] [Shown] in
theorem optioned : Optioned := fun m _ ρ _ => by
  cases m <;> by_cases d : ρ.dist = .uniform <;> simp [wire, Fewer.option, suite, attempts, pre, d]
end Rime.Mldsa87.MaskedForm.Tie
