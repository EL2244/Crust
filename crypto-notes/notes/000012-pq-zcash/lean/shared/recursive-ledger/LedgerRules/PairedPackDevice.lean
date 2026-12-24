import LedgerRules.ExactTwins
import LedgerRules.PairedPackGrid
/-! The lift phi on the design: view <= L0 (phi x), honest runs, closers on the G-grid (the recursive design: G = 16), with or without turns. -/
namespace LedgerRules.Criterion
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch LedgerRules.Priv.DeliverySim LedgerRules.Priv.TallyMatch.IndexedForms
variable {P : Par} {two : Bool} (G : Nat) (dc : AllowedLeakage.Decl)
/-- takes is a test; the proof does not use it -/
def inTwo (g : CoreLeakView.Dial) (C : List Role) (x : List Ev) : Bool := inPool g x && IndexedForms.two G g dc C x && takes g dc x
/-- leakY for C; the class is C's -/
abbrev atY (g : CoreLeakView.Dial) (C : List Role) : Leak := fun C' => if C' = C then leakY g dc C else leakK g C'
theorem two_hk {R C} (C' x y) (a : inTwo G dc (dialOf P two R) C x = true) (b : inTwo G dc (dialOf P two R) C y = true) (hb : x.map PostAnswers.hbit = y.map PostAnswers.hbit)
    (l : LeakEq (atY dc (dialOf P two R) C C' x) (atY dc (dialOf P two R) C C' y)) : HK (dialOf P two R) C' x y := by
  simp only [inTwo, Bool.and_eq_true] at a b
  by_cases e : C' = C
  · subst e; rw [show atY dc _ C' C' = _ from if_pos rfl] at l; exact hk_two ⟨rfl, rfl, fun _ => rfl⟩ a.1.2 b.1.2 hb l
  · rw [show atY dc _ C C' = _ from if_neg e] at l; exact kk_of_iso ⟨rfl, rfl, fun _ => rfl⟩ l
theorem two_K (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (hw : P.win.toNat < 2 ^ 63) (R mde C) [Lives P two R] :
    let B := inTwo G dc (dialOf P two R) C; let L := atY dc (dialOf P two R) C
    (PrivOn (design P two R) mde B L ∧ Count (design P two R) mde B L) ∧ Whole (design P two R) mde B L :=
  have an := @Bool.and_eq_true_iff
  have t := (twins_Q R hP hv hl hw mde).sub (B := inTwo G dc (dialOf P two R) C) fun _ h => (an.1 (an.1 h).1).1
  have k := fun C' x y a b n => two_hk G dc (C := C) C' x y a b (hbit_pasv (t.cls x a).2.2 (t.cls y b).2.2 n)
  ⟨t.law (dial_ok hP hv R) k, t.whole (dial_ok hP hv R) k⟩
end LedgerRules.Criterion
#print axioms LedgerRules.Criterion.two_K
