import Common.Ladder.Proof.OpenKeys
/-! # The game with opened keys can be won, and an opened key does not count -/
noncomputable section
namespace Common.Ladder.Witness
open Classical

/-- A scheme under which every signature verifies. -/
def lax : SigScheme Empty fun _ => Unit := ⟨Unit, Unit, Unit, pure ((), ()), fun _ _ => pure none, fun _ _ _ => pure True⟩
/-- A forger that opens nothing wins for sure, and one that opens the key under which it forges never wins. -/
def OpeningCounts : Prop := ∀ strong, openMany lax .closed strong (G := 1) (fun _ => pure (0, [], ())) = 1 ∧
  openMany lax .closed strong (G := 1) (fun _ => .ask (.inr 0) fun _ => pure (0, [], ())) = 0
theorem pr_pure (a : Prop) : Env.closed.Pr (pure a) = if a then 1 else 0 := by
  rw [pr_eq]; simp only [win_pure, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]; split_ifs <;> simp
theorem openingCounts : OpeningCounts := fun strong =>
  ⟨(pr_pure _).trans (if_pos ⟨trivial, List.not_mem_nil, by cases strong <;> simp⟩),
    (pr_pure _).trans (if_neg fun h => h.2.1 List.mem_cons_self)⟩
end Common.Ladder.Witness
