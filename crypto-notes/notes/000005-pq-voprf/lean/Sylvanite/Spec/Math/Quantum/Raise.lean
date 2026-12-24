import Sylvanite.Spec.Lemmas.Math.Quantum.LocalInst
import Sylvanite.Spec.Lemmas.Math.Oracle.Bridge
/-! The oracle on strings from the typed oracle and side tables, for running an adversary on strings over typed queries. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Bridge
open Sylvanite.Comp Quantum Final
variable {Bq A Q : Type} {R : Q → Type} (β : Bridge Bq A Q R)
/-- The tables of the simulator: remainders, and strings that encode nothing. -/
abbrev SideR : Q ⊕ Bq → Type := SumR β.Rest (RB Bq A)

instance [Fintype A] (q : Q ⊕ Bq) : Fintype (β.SideR q) := by cases q <;> infer_instance
/-- The oracle on strings from the typed oracle and the tables. -/
noncomputable def toLocal : Local (RB Bq A) R β.SideR where
  Φ H T b := (β.dec b).elim (T (.inr b)) fun x => (β.split x.1).symm (H x.1, T (.inl x.1)) x.2
  link b := (β.dec b).elim (ask (Q := Q ⊕ (Q ⊕ Bq)) (R := SumR R β.SideR) (.inr (.inr b))) fun x =>
    ask (Q := Q ⊕ (Q ⊕ Bq)) (R := SumR R β.SideR) (.inl x.1) >>= fun r =>
      (fun t => (β.split x.1).symm (r, t) x.2) <$>
        ask (Q := Q ⊕ (Q ⊕ Bq)) (R := SumR R β.SideR) (.inr (.inl x.1))
  link_eval H T b := by cases h : β.dec b <;> simp [joinH, PMF.pure_map]
  link_cost b := by
    cases β.dec b
    · exact (Cost.ask _).mono (Nat.zero_le _)
    · exact (Cost.ask _).bind (m := 0) fun _ => (Cost.ask _).map _
  src b := (β.dec b).map (·.1)
  side b := {(β.dec b).elim (.inr b) fun x => .inl x.1}
  dep b H H' T T' h h' := by
    cases e : β.dec b with
    | none => simpa [e] using h'
    | some x =>
      have := h' (.inl x.1) (by simp [e])
      simp [h x.1 (by simp [e]), this]

end Sylvanite.Bridge
