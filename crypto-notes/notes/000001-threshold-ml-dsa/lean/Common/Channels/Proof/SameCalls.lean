import Common.Channels.Statement.Goals
import Common.Channels.Proof.IdealBoard
/-! # The simulator's calls -/
noncomputable section
namespace Common.Channels
open Classical Common.Threshold Suite
variable {τ : Types} [LinearOrder τ.Id] {O α β : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}
  (bad : τ.Id → Prop)
theorem calls_of_only {Q : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R β} (h : Only (fun _ => False) p) : p.Calls o 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact h.1.elim
theorem run_free (s : Sim Γ) (c) (p : Γ.Code β) : (s.run bad c p).Calls (fun _ => true) 0 := calls_of_only (only_run bad s c p)
theorem part_one {M : Type} [AddCommGroup M] [Fintype M] (i S shown) {y : Looks ρ (Option M)} (h : y.Calls (fun _ => true) 1) :
    (part bad i S shown y).Calls (fun _ => true) 1 := by
  simp only [part]; split_ifs; exacts [h.map, Prog.Calls.sample _ _]
theorem emit_one (i n e) (s : Sim Γ) (x) : (s.emit bad i n e x).Calls (fun _ => true) 1 := by
  cases x <;> simp only [Sim.emit]
  · split_ifs
    exacts [(run_free ..).bind_le (fun _ => (part_one bad _ _ _ (.call_one _)).bind_le (fun _ => .pure _ 0) le_rfl) le_rfl, trivial]
  · split_ifs
    exacts [(run_free ..).bind_le (fun _ _ => (run_free ..).bind_le (fun _ => .pure _ 0) le_rfl) zero_le_one, trivial]
  · split
    exacts [(part_one bad _ _ _ (.call_one _)).bind_le (fun _ _ => (run_free ..).bind_le (fun _ => .pure _ 0) le_rfl) le_rfl, trivial]
  · split_ifs
    exacts [(run_free ..).map.mono zero_le_one, trivial]
  · trivial
theorem emitAll_calls (i n e) : ∀ (l : List (Act ρ Unit Unit)) (s : Sim Γ),
    (emitAll (Sim.emit bad i n e) l s).Calls (fun _ => true) l.length
  | [], _ => trivial
  | x :: l, s => (emit_one bad i n e s x).bind_le (fun r => (emitAll_calls i n e l r.2).bind_le (fun _ => .pure _ 0) le_rfl)
      (by simp [add_comm])
theorem looking_calls {o : Move P.onBoard → Bool} {k m : ℕ} (ho : ∀ x, (o (.ideal none (.inr (.inr x)))).toNat ≤ k) {p : Looks ρ β}
    (h : p.Calls (fun _ => true) m) : (looking (P := P) p).Calls o (k * m) :=
  .via (fun x => by exact ⟨by simpa using ho x, fun _ => trivial⟩) h
theorem sameCalls : SameCalls := fun τ _ O α RO ρ P Γ A b m => by
  refine ⟨fun o step a hA w => ?_, fun hA w => .map (.serve (fun x s => ?_) (hA _) _)⟩
  · have look {β : Type} (p : Looks ρ β) : (looking (P := P) p).Calls (marks o step a) 0 := by
      induction p with
      | ret a => trivial
      | draw p k ih => exact ih
      | ask x k ih => exact ⟨le_rfl, fun _ => ih _⟩
    have := Prog.Calls.serve (o' := marks o step a) (k := 1) (h := Sim.answer (P := P) (Γ := Γ) (fun i => (w.2 i).isSome) b)
      (fun x s => ?_) (hA (w.1, fun i => (w.2 i).map (·, .init Γ))) .init
    · rw [one_mul] at this
      exact this.map
    rw [one_mul]
    rcases x with x | ⟨i, n, x⟩ | i | ⟨c, y | y⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
    · refine (look _).bind_le (fun r => ⟨le_rfl, fun o => ?_⟩) (zero_add _).le
      cases o with
      | none => trivial
      | some o => exact (look _).bind_le (fun _ => Prog.Calls.pure _ 0) (Nat.zero_le _)
    · trivial
    · exact ⟨le_rfl, fun _ => trivial⟩
    · rw [Sim.answer]
      split_ifs
      exacts [(look _).map, trivial]
  · rcases x with x | ⟨i, n, x⟩ | i | ⟨c, y | y⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
    · refine (looking_calls (k := 1) (m := 1) (fun _ => le_rfl) ((run_free ..).bind_le (b := 1) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) le_rfl)).bind_le
        (b := b + 2) (fun r => ⟨by simp [Move.isOracle], fun o => ?_⟩) (by simp [realMoves]; omega)
      cases o with
      | none => trivial
      | some o =>
        refine (looking_calls (k := 1) (m := 1 + b) (fun _ => le_rfl) ((Prog.Calls.call_one _).bind fun h =>
          (emitAll_calls ..).mono (List.length_take_le _ _))).bind_le (fun _ => .pure _ 0) (by simp [Move.isOracle]; omega)
    · trivial
    · exact ⟨by simp [Move.isOracle, realMoves], fun _ => trivial⟩
    · rw [Sim.answer]
      split_ifs
      exacts [((looking_calls (k := 1) (fun _ => by simp [Move.isOracle]) (run_free ..)).mono (by simp)).map, trivial]
end Common.Channels
