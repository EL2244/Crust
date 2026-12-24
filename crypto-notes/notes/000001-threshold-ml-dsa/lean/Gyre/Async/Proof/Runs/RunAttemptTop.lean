import Gyre.Async.Proof.Runs.RunAttemptDef

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun

section Generic

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ} {s : Sid ℕ A} {D : Stmts ℕ A}

theorem openedAt_quiet {y : Proc ℕ A} {ys : List (Fact ℕ A)} (hy : ∀ z ∈ ys, stepOfFact z = none) (st : Step) :
    (addMem ys y).openedAt s st = y.openedAt s st := by
  simp only [addMem, Proc.openedAt, List.findSome?_append]
  rw [List.findSome?_eq_none_iff.2 fun z hz => ?_, Option.none_or]
  have := hy z hz
  cases z <;> simp_all [stepOfFact]

theorem heldDec_after {y : Proc ℕ A} {st : Step} {ys : List (Fact ℕ A)} (hy : ∀ z ∈ ys, stepOfFact z = some (s, st))
    (k : Dec) : (addMem ys y).heldDec s k = y.heldDec s k := by
  simp only [addMem, Proc.heldDec, List.findSome?_append]
  rw [List.findSome?_eq_none_iff.2 fun z hz => ?_, Option.none_or]
  have := hy z hz
  cases z <;> simp_all [stepOfFact]

theorem lookup_chain : ∀ (k : ℕ) (u : Step), (chainPre c s D k).lookup u =
    if ∃ j < k, u = .pre j then some (valsAt (chainPre c s D k) u) else none
  | 0, u => by simp [chainPre]
  | k + 1, u => by
    have ih := lookup_chain k u
    unfold valsAt at ih ⊢
    rw [chainPre_succ, List.lookup_append]
    by_cases h : ∃ j < k, u = .pre j
    · rw [if_pos h] at ih
      obtain ⟨j, hj, e⟩ := h
      rw [if_pos ⟨j, by omega, e⟩, ih]
      rfl
    · rw [if_neg h] at ih
      rw [ih]
      by_cases e : u = .pre k
      · subst e
        simp [List.lookup]
      · rw [if_neg]
        · simp [List.lookup, beq_false_of_ne e]
        · rintro ⟨j, hj, rfl⟩
          exact h ⟨j, lt_of_le_of_ne (by omega) fun e' => e (by rw [e']), rfl⟩

end Generic

end JoinRun
end Gyre.Async
