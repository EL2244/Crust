import Seed.OwnKeys.Statement.Late
/-! # The rule of late release can be obeyed, and it is needed -/
namespace Seed.OwnKeys.Late.Witness
open Classical Finset

/-- N = 4, T = 3, party 3 corrupt: three parties notarize view 0. -/
def start : List (Vote 4) := [⟨2, .notarize, 0, 0⟩, ⟨1, .notarize, 0, 0⟩, ⟨0, .notarize, 0, 0⟩]
theorem certified : Certified 3 start 0 :=
  ⟨.notarize, 0, le_trans (by decide : 3 ≤ #({0, 1, 2} : Finset (Fin 4))) (card_le_card fun j hj => by
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> simp [voters, start, Vote.For])⟩
/-- A log that obeys the rule and ends in an honest vote of view 1, which carries the release of view 0. -/
theorem obeyed : Ruled 3 {0, 1, 2} (⟨0, .notarize, 1, 0⟩ :: start) ∧ (⟨0, .notarize, 1, 0⟩ : Vote 4).Carries 0 :=
  ⟨⟨by simp [start, Ruled], fun _ => .inr (.inl certified)⟩, rfl⟩
/-- Control: an honest vote one view ahead breaks the rule, and it releases view 0 before any honest vote of it. -/
theorem ahead : ¬ Ruled 3 {0, 1, 2} [(⟨0, .notarize, 1, 0⟩ : Vote 4)] ∧ (⟨0, .notarize, 1, 0⟩ : Vote 4).Carries 0 ∧
    ¬ 3 - 1 ≤ #(({0, 1, 2} : Finset (Fin 4)) ∩ voters [] (fun _ => True) 0) :=
  ⟨by simp [Ruled, Certified, voters], rfl, by simp [voters]⟩
/-- T notarize votes on two blocks of an equivocating leader are no certificate. -/
theorem split : ¬ Certified 3 [(⟨2, .notarize, 0, 1⟩ : Vote 4), ⟨1, .notarize, 0, 0⟩, ⟨0, .notarize, 0, 0⟩] 0 := by
  rintro ⟨c, b, h⟩
  have : ∃ A : Finset (Fin 4), #A ≤ 2 ∧ voters [(⟨2, .notarize, 0, 1⟩ : Vote 4), ⟨1, .notarize, 0, 0⟩,
      ⟨0, .notarize, 0, 0⟩] (Vote.For c b) 0 ⊆ A := by
    by_cases hb : b = 0
    · refine ⟨{0, 1}, by decide, fun j hj => ?_⟩
      cases c <;> simp [voters, Vote.For, hb] at hj ⊢
      omega
    · refine ⟨{2}, by decide, fun j hj => ?_⟩
      cases c <;> simp [voters, Vote.For, Ne.symm hb] at hj ⊢
      omega
  obtain ⟨A, h2, hA⟩ := this
  have := card_le_card hA
  omega
/-- Control: with 2f slots, N - f signers may hold f of them alone. -/
theorem short : ¬ 1 + 1 ≤ #(({0, 1} : Finset (Fin 4)) ∩ {1, 2, 3}) := by decide
end Seed.OwnKeys.Late.Witness
