import LedgerRules.SortBuiltSlot
import LedgerRules.SortGrid
/-! The grid theorems on the built slot hQuad. -/
namespace LedgerRules.QuadSorting
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.PassiveSlot LedgerRules.Criterion.PlanWorlds.WireOrder LedgerRules.Priv.TallyMatch LedgerRules.Priv.DeliverySim
variable {P : Par} {two : Bool} {d m R : Nat} (em : Bool) (h : P.QuadOk two false d m R) [fl : Flo P (hQuad P two false d m R)] (mde : Mode) (a : List Acct) (C : List Role) (f : Doc Unit → Nat) (F : Doc Unit → Doc Unit)
theorem All.leak {D mde B L L' a C} (k : All D mde B L a C) (e : L C = L' C) : All D mde B L' a C := by
  simp only [All, Law, PrivAtO, CountAtO, FrO, WholeAtO, ← e] at k ⊢; exact k
include h
theorem ruled_of (dc) {B} (s : ∀ x, B x = true → inPool (dialOf P two R) x = true ∧ corBase (dialOf P two R) dc x = true ∧
    LedgerRules.Sort.policy f F (dialOf P two R) dc C x = true) : Cores P two d m R em (All · mde · (leakBaseD dc) a C) C B := by
  let L : Leak := fun C' => if C' = C then leakBaseD dc C else leakK (dialOf P two R) C'
  have k := honest em h mde a C (.inl rfl) (B := B) (L := L) (fun x b => (s x b).1) fun C' x y p q hb l => by
    by_cases e : C' = C
    · subst e; rw [show L C' = _ from if_pos rfl] at l
      exact hk_rel ⟨rfl, rfl, fun _ => rfl⟩ (s x p).2.1 (s y q).2.1 hb (s x p).2.2 (s y q).2.2 l
    · rw [show L C' = _ from if_neg e] at l; exact kk_of_iso ⟨rfl, rfl, fun _ => rfl⟩ l
  have e : L C = leakBaseD dc C := if_pos rfl
  exact ⟨k.1.leak e, k.2.1.leak e, k.2.2.leak e⟩
theorem grid (ow : P.own = false) (dc) : let g := dialOf P two R
    Cores P two d m R em (All · mde · (leakBaseD dc) a C) C fun x => inPool g x && decl g dc x && LedgerRules.Sort.policy f F g dc C x :=
  ruled_of em h mde a C f F dc fun x b => by simp only [Bool.and_eq_true] at b; exact ⟨b.1.1, cor_of_decl P.MAX.toNat_lt ow b.1.2, b.2⟩
end LedgerRules.QuadSorting
#print axioms LedgerRules.QuadSorting.grid
