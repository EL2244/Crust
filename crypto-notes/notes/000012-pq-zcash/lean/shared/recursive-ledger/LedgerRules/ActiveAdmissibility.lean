import LedgerRules.AdmissibilityClause
import LedgerRules.ActiveSlotNames
import LedgerRules.ActiveWorldTransfer
/-! Lemmas toward the second clause of PrivOn (admissibility): move tags agree on related inputs, and related sane views give Tw. -/
namespace LedgerRules.Criterion.ActiveSlot
open LedgerRules.BuiltQuadSlot _root_.QuadSlotNames _root_.QuadSlotNames.LedgerRules.Criterion
variable [Dm]
open LedgerRules.ChainCircuits LedgerRules.Priv
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {lt lt' : Term → Term → Bool} {S : Term → Term → Prop}
  {w : World (KC P two R lt)} {w' : World (KC P two R lt')}
theorem tag_eq (m : Move (KC P two R lt)) : ((tagD m.input).getD 0).toNat = mtag m := by
  cases m with
  | plan => rw [tag_plan]; rfl
  | join _ _ hos => cases hos <;> rfl
  | _ => rfl
theorem _root_.LedgerRules.Criterion.PR.mtagQuad {Q} {m : Move (KC P two R lt)} {m' : Move (KC P two R lt')} (h : PR Q m.input m'.input) : mtag m = mtag m' := by
  rw [← tag_eq, h.tag, tag_eq]
theorem tw_of (a : Sane accts roles w) (b : Sane accts roles w') (u : BiU S) (o : OrdPair lt lt' (C2 S))
    (h : PR (C2 S) (.list (w.view.map (·.wire lt))) (.list (w'.view.map (·.wire lt')))) : Tw accts roles S w w' := by
  rw [← wire_list, ← wire_list] at h
  have x := (unwire h).mem; have y := (unwire (h.flip.mono fun _ _ _ _ => Cl.flip)).mem
  rw [toList_list, toList_list] at x y
  exact ⟨a, b, u, o, x, y⟩
end LedgerRules.Criterion.ActiveSlot
