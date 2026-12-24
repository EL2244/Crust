import NistP.Small.Aeneas.Portable.Ops
import Mathlib.Tactic.IntervalCases
/-! # A method changes no run but 1 and 17, and no writer of a kept comb -/
namespace NistP.Small.Aeneas.Port
variable {D : Dump} (E : Dump) (h : D.combs.length = 4 ∧ D.programs.length = 21 ∧ D.writers.length = 4 ∧ D.choice = 0)
include h

theorem runOk_under {i} (hi : i < 15) (one : i ≠ 1) : runOk (D.under E) i = runOk D i := by
  obtain ⟨a, b, -, z⟩ := h
  have p : prog (D.under E) i = prog D i := by
    simp only [prog, Dump.under, show i ≠ 17 by omega, show ¬ 15 ≤ i by omega, if_false, List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_ne (by interval_cases i <;> first | decide | exact absurd rfl one)]
  have b1 : D.consts.base = false := by simp [Dump.consts, Dump.has, z]
  have b2 : (D.under E).consts.base = false := b1
  funext A
  unfold runOk tree
  rw [p]
  cases D with | mk _ _ _ _ _ _ _ _ combs _ writers =>
    dsimp only at z; subst z
    match combs, a, b1, b2 with
    | [_, _, _, _], _, b1, b2 => interval_cases i <;> first | exact absurd rfl one | (simp only [Expect.program, b1, b2, Bool.false_eq_true, if_false]; rfl) | rfl

theorem writerOk_under {i} (hi : i ∈ [0, 1, 3]) : writerOk (D.under E) i = writerOk D i := by
  obtain ⟨a, -, c, -⟩ := h
  funext A
  cases D with | mk _ _ _ _ _ _ _ _ combs _ writers =>
    match combs, a, writers, c with
    | [_, _, _, _], _, [_, _, _, _], _ => simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> rfl

end NistP.Small.Aeneas.Port
