import Common.Channels.Quantum.Proof.Named
import Common.Hops.Main
/-! # Gains and counts of moves pass through the simulator -/
noncomputable section
namespace Common.Channels.Quantum.Onward
open Classical Common.Hop Common.Threshold
variable {τ : Types} [LinearOrder τ.Id] {O α : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}

theorem looking_quiet {β : Type} (p : SimProg ρ Γ β) : (looking (P := P) p).Calls (onBelow Move.isOracle) 0 := by
  induction p with
  | ret => trivial
  | draw q k ih => exact ih
  | ask x k ih => cases x <;> exact ⟨le_rfl, fun _ => ih _⟩
theorem answer_quiet (s : QSim Γ) (b : ℕ) (x : Move (Real P Γ)) (hx : ¬ quantumMove x) : (s.answer b x).Calls (onBelow Move.isOracle) 0 := by
  rcases x with x | ⟨i, n, x⟩ | i | ⟨c, y | y⟩
  · exact absurd rfl hx
  · refine (looking_quiet _).bind_le (b := 0) (fun r => ⟨le_rfl, fun o => ?_⟩) le_rfl
    cases o with
    | none => trivial
    | some o => exact (looking_quiet _).bind_le (fun _ => .pure _ 0) le_rfl
  · trivial
  · exact ⟨le_rfl, fun _ => trivial⟩
  · cases y
    case G => exact absurd rfl hx
    all_goals
      simp only [QSim.answer]
      split_ifs
      exacts [(looking_quiet _).map, trivial]
/-- The simulator makes no call of an oracle of its own. -/
theorem sim_quiet (b : ℕ) : (simLayer (P := P) (Γ := Γ) (α := α) b).Steps quantumMove (onBelow Move.isOracle) (fun _ => True) 0 :=
  ⟨fun _ => trivial, fun x s hx _ => spends_of (answer_quiet s b x hx).law (Hop.leaves_true _), fun _ _ _ => trivial⟩
theorem holds : Onward := fun τ _ O α RO ρ P Γ A v b M hM => by
  have p := Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ (Hop.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sim_reads (P := P) (Γ := Γ) (α := α) b)).1
  refine ⟨p.2.1 _ _ ((Hop.owns _ _ _ _ _ _ _ _ _ _ _ _ _ hM).1 _ _ (sim_moves b)), fun hv => ?_⟩
  have := p.1 ⟨.init fun _ => False⟩ _ _ _ ((Hop.owns _ _ _ _ _ _ _ _ _ _ _ _ _ hM).1 _ _ (sim_quiet b)) hv
  rwa [zero_mul] at this
end Common.Channels.Quantum.Onward
