import Common.Channels.Quantum.Statement.Solvers
import Common.Tools.Calls
/-! # The simulator passes steps and calls on one for one -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Common.Threshold
variable {τ : Types} [LinearOrder τ.Id] {O α : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}
  {o : O → Bool} {step : Bool} {a : P.Ask → Bool}

omit [LinearOrder τ.Id] in
theorem looking_unmarked {β : Type} (p : SimProg ρ Γ β) :
    (looking (P := P) p).Calls (Sum.elim (marks o step a) fun _ => false) 0 := by
  induction p with
  | ret => trivial
  | draw q k ih => exact ih
  | ask x k ih => cases x <;> exact ⟨le_rfl, fun _ => ih _⟩
theorem answer_marks (s : QSim Γ) (b : ℕ) (x : Move (Real P Γ)) :
    (s.answer b x).Calls (Sum.elim (marks o step a) fun _ => false) (1 * (realMoves o step a x).toNat) := by
  rw [one_mul]
  rcases x with x | ⟨i, n, x⟩ | i | ⟨c, y | y⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine (looking_unmarked _).bind_le (b := step.toNat) (fun r => ⟨le_rfl, fun u => ?_⟩) (zero_add _).le
    cases u with
    | none => trivial
    | some u => exact ((looking_unmarked _).bind_le (fun _ => .pure _ 0) le_rfl).mono (Nat.zero_le _)
  · trivial
  · exact ⟨le_rfl, fun _ => trivial⟩
  · cases y
    all_goals
      simp only [QSim.answer]
      split_ifs
    exacts [(looking_unmarked (P := P) _).map, trivial, (looking_unmarked (P := P) _).map, trivial, (looking_unmarked (P := P) _).map, trivial]
theorem sameCalls_holds : SameCalls := fun τ _ O α RO ρ P Γ A b m o step a hA w => by
  refine .map ((Prog.Calls.serve (o := Sum.elim (marks o step a) fun _ => false) (k := 1) (m := m) (fun y T => ?_) ?_ _).mono (one_mul _).le)
  · rcases y with y | z
    · exact (Prog.Calls.call y).map.mono (one_mul _).ge
    · simp only [keeps]
      split
      exacts [trivial, fun _ => trivial]
  · exact ((Prog.Calls.serve (k := 1) (fun x s => answer_marks s b x) (hA _) _).mono (one_mul _).le).bind_le (b := 0)
      (fun _ => .pure _ 0) le_rfl
end Common.Channels.Quantum
