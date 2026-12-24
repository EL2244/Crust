import Reshare.Proof.Shift
import Mathlib.Algebra.Field.ZMod

/-! A plan that meets the premises, and a reader with one place too many. -/

namespace Reshare.Shift.Witness

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Three parties over the field with five elements, at degree one. Runs 0 and 1 both deal from
the first sharing (a retry), and run 2 deals from the sharing that run 1 made. -/
def plan : Plan (ZMod 5) (Fin 3) where
  x i := (i.val + 1 : ℕ)
  x_injective := by decide
  x_ne_zero := by decide
  runs := 3
  degree _ := 1
  source r := if r = 2 then 2 else 0
  source_le r := by split <;> omega
  dealers r := if r = 1 then {1, 2} else {0, 1}
  enough r _ := by split <;> decide

/-- A reader within the bound: one place of the first sharing and one of the last. -/
def within (τ : List (Place plan × View plan)) : Place plan :=
  if τ.length = 0 then (⟨0, by decide⟩, 0) else (⟨3, by decide⟩, 1)

/-- Its transcripts meet the premise of the claim on secrecy. -/
theorem within_bound (see : Place plan → View plan) (k : ℕ) :
    (exposed plan (transcript within see 2) k).card ≤ plan.degree k := by
  by_cases h0 : 0 = k
  · subst h0; simp [exposed, transcript, within, plan]
  · by_cases h3 : 3 = k
    · subst h3; simp [exposed, transcript, within, plan]
    · simp [exposed, transcript, within, plan, h0, h3]

/-- A reader of two places of the last sharing. -/
def beyond (τ : List (Place plan × View plan)) : Place plan :=
  if τ.length = 0 then (⟨3, by decide⟩, 0) else (⟨3, by decide⟩, 1)

/-- With one place more the transcript fixes the secret. -/
theorem beyond_fixes (s s' : ZMod 5) (ω ω' : Coins plan)
    (h : transcript beyond (view plan s ω) 2 = transcript beyond (view plan s' ω') 2) : s = s' := by
  simp only [transcript, beyond, List.length_nil, List.length_cons, if_true, List.cons.injEq,
    Prod.mk.injEq, true_and, and_true, Nat.zero_add, Nat.one_ne_zero, if_false] at h
  have h1 : share plan s ω 3 1 = share plan s' ω' 3 1 := congrArg Prod.fst h.1
  have h0 : share plan s ω 3 0 = share plan s' ω' 3 0 := congrArg Prod.fst h.2
  have a := keeps _ _ plan s ω 3 {0, 1} (by decide) (by decide)
  have b := keeps _ _ plan s' ω' 3 {0, 1} (by decide) (by decide)
  rw [Finset.sum_pair (by decide)] at a b
  rw [← a, ← b, h0, h1]

/-- So the counts differ: the claim on secrecy fails without its bound. -/
theorem counts_differ :
    count plan 0 beyond 2 (transcript beyond (view plan 0 0) 2)
      ≠ count plan 1 beyond 2 (transcript beyond (view plan 0 0) 2) := by
  have none : count plan 1 beyond 2 (transcript beyond (view plan 0 0) 2) = 0 := by
    unfold count
    simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ω _ h
    exact absurd (beyond_fixes 1 0 ω 0 h) (by decide)
  rw [none]
  unfold count
  exact Finset.card_ne_zero.mpr ⟨0, by simp⟩

end Reshare.Shift.Witness
