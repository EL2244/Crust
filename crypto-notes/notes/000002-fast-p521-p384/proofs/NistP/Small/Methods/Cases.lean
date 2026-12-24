import NistP.Small.Check.X86
/-! # A case from its parts -/
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86

theorem caseOk_of {p F le d} {D : Dump} {i a} {ls : List (List Nat)} (t : F.ifma = true) (j : D.judged i le d.means a (F.lanes == 0) = true)
    (h : ∀ l ∈ ls, l.all (fun v => runOk p F d (D.paced v) i a) = true) : caseOk p F le d D (ls.flatten, i) = true :=
  foundOk_of (a := a) (by
    simp only [Field.tried, t, if_true, Bool.and_eq_true, List.all_flatten, List.all_eq_true] at h ⊢
    exact ⟨j, h⟩)

end NistP.Small.X86
