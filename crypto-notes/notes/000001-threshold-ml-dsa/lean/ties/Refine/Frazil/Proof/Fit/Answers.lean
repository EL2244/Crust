import Refine.Frazil.Proof.Fit.Requests
/-! # The length of an answer -/
noncomputable section
namespace Refine.Frazil.Fit
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical Holder Desk

theorem answers_holds : Answers := by
  intro aes s m o f reply y p row fl _ ⟨l1, l2, l3⟩ sh ix hd e
  obtain ⟨-, k2, -, k4, -, -, k7, -, -, -, -, -, -, -, k15, -⟩ := Proof.Lists.keeps_holds aes s m o f.asked reply y fl e
  have ha := fl.accept
  have first : o.accept = [] ↔ f.opened = 0 := by rw [← l3, List.length_eq_zero_iff]
  refine ⟨?_, k2.trans l1, by rw [k4, l2], ?_⟩
  · rw [k15 row, l2, l3, ← ix]
    simp only [answerLength, Live.cutBytes, Live.answerBytes, if_pos hd, if_neg sh, Live.headsEnd, Live.masksFrom, Live.bodiesFrom, Live.keys,
      Live.keepers, Live.bodies, Live.masks, first, decide_eq_true_eq, p]
    by_cases t : Three s.share.group.profile <;> simp only [t, if_true, if_false, true_and, false_and] <;> split_ifs <;> omega
  · unfold Live.bodies
    by_cases t : Three s.share.group.profile <;> simp only [p, t, if_true, if_false] at k7 ha ⊢ <;> omega

end Refine.Frazil.Fit
