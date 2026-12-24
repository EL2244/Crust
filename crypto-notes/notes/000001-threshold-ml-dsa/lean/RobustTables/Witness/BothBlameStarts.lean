import RobustTables.Witness.BothBlameFail
import RobustTables.Proof.Passes.Foul.BudgetGiven

/-! # Blame with the run on messages: the coordinator starts, and where the silent cheaters end a batch -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint Joined
open RobustTables.Both (Fns Hid)
open RobustTables.Sworn (Keys)
set_option linter.unusedSectionVars false
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C}
namespace Starting
theorem ends_leaves {α : Type} {P : α → Prop} {A : J.Player C α} (h : Leaves P A) (u b) : Ends U w Q key g t (fun a _ _ => P a) A u b := fun y hy => by
  rw [run_eq] at hy
  exact Passes.Giving.leaves_law (Passes.Giving.leaves_serve h u) _ y hy
theorem key_signers (hk : KeyTest key.2) (b : Keys J.Y) : Ends U w Q key g t (fun r _ _ => r = some key.pub) (Joint.signers (J := J) (C := C) .key) (State.first J C) b := by
  have e : Joint.passed (J := J) (C := C) (Firm.signers .key) = lifted (Run.calling .key) :=
    congrArg (Prog.ask _) (funext fun r => by cases r <;> rfl)
  rw [Joint.signers, e]
  refine ends_map (ends_lifted (s := Both.first J C) (plain_mv id rfl) (Run.ends_mv (x := .late (.call .key fun _ => {})) fun y hy => ?_))
  simp only [Course.moved, Run.move_eq] at hy
  rw [(Controls.key_ends hk).1 hy]; rfl
/-- On the network, beside any cheaters, the order for the key gives the key. -/
theorem key_given (hk : KeyTest key.2) (Z : J.Cheats C) (N) (b : Keys J.Y) :
    Ends U w Q key g t (fun r _ _ => r.1 = some key.pub) (network Z (.inr .key) N) (State.first J C) b := by
  refine ends_seq (ends_seq ((key_signers hk b).mono ?_))
  rintro _ u b' rfl
  refine ends_seq (ends_leaves (P := fun _ => True) (Passes.Giving.leaves_true _) u b' |>.mono fun r u b _ => ends_pure ?_)
  refine ends_leaves (P := fun r : Option Public × J.Net Z.σ => r.1 = some key.pub) ?_ _ _
  refine Passes.Giving.leaves_bind (Passes.Giving.leaves_true _) fun _ _ => Passes.Giving.leaves_bind (Passes.Giving.leaves_true _) fun _ _ =>
    Passes.Giving.leaves_bind (Passes.Giving.leaves_true _) fun _ _ => Passes.Giving.leaves_bind (Passes.Giving.leaves_true _) fun _ _ =>
    Passes.Giving.leaves_bind (Passes.Giving.leaves_true _) fun _ _ => rfl
theorem batches_stay (k : Public) (Q : ℕ) (next : Books p → Turn p) (n : ℕ) {x} {B : Books p} (i : x ∈ B.batches) :
    Leaves (fun B' => x ∈ B'.batches) (session (X := X) k Q next n B) := by
  induction n generalizing B with
  | zero => exact i
  | succ n ih =>
    rw [Luck.Whole.session_succ]
    refine Passes.Giving.leaves_bind (P := fun B' => x ∈ B'.batches) ?_ fun B' e => ih e
    unfold Luck.Whole.turn
    split
    · cases next B with
      | batch b size => exact Passes.Giving.leaves_map (Passes.Giving.leaves_true _) fun r _ => by cases r <;> exact List.mem_cons_of_mem _ i
      | list l plan => exact Passes.Giving.leaves_map (Passes.Giving.leaves_true _) fun r _ => by cases r <;> exact i
      | rest => exact i
    · exact i
end Starting
open Starting

/-- **The coordinator starts.** With a key that passes its test and a first batch that the books admit, this batch stands in the books at each end, beside any cheaters. -/
theorem coordinator_starts (hk : KeyTest key.2) (Z : J.Cheats C) (next : Books p → Turn p) {c a} (e : next {} = .batch c a) (adm : Books.Admits {} X Q (.batch c a)) (n : ℕ) (b : Keys J.Y) :
    Ends U w Q key g t (fun r _ _ => ∃ x, (c, x) ∈ r.1.batches) (together Z Q next (n + 1)) (State.first J C) b := by
  rw [Joint.together, coordinator, serve_seq, order, serve_call]
  refine ends_seq ((key_given hk Z _ b).mono ?_)
  rintro ⟨_, N⟩ u b' rfl
  refine ends_leaves (P := fun r : Books p × J.Net Z.σ => ∃ x, (c, x) ∈ r.1.batches) (Passes.Giving.leaves_serve (P := fun B : Books p => ∃ x, (c, x) ∈ B.batches) ?_ _) _ _
  show Leaves _ (session key.pub Q next (n + 1) {})
  rw [Luck.Whole.session_succ]
  refine Passes.Giving.leaves_bind (P := fun B : Books p => ∃ x, (c, x) ∈ B.batches) ?_ fun B ⟨x, h⟩ => Passes.Giving.leaves_mono (batches_stay _ Q next n h) fun _ h => ⟨x, h⟩
  rw [Luck.Whole.turn, e, if_pos adm]
  exact Passes.Giving.leaves_map (Passes.Giving.leaves_true _) fun r _ => by cases r <;> exact ⟨_, List.mem_cons_self⟩
/-- **With nobody corrupt, a sound end has no batch that ended in an event.** -/
theorem sound_alone {σ} {next H} {B : Books p} {N : X.Net σ} {s m} (h : Sound ∅ next H key B N s m) {c x} (i : (c, x) ∈ B.batches) : ∃ y, x = .inr y := by
  cases x with
  | inr y => exact ⟨y, rfl⟩
  | inl e => obtain ⟨⟨j, hj⟩, sub⟩ := h.batches.1 c e i; simpa using sub hj
/-- **A rule that always rests does nothing.** -/
theorem rule_rests (k : Public) (Q n : ℕ) (B : Books p) : session (X := X) k Q (fun _ => .rest) n B = pure B := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Luck.Whole.session_succ, Luck.Whole.turn, if_neg (show ¬ B.Admits X Q .rest from id), pure_bind, ih]
/-- **A cheater that gives no root ends the batch at the lock.** The round of the coordinator ends in an event that holds it as late, on all answers. -/
theorem lock_throws {Z : J.Cheats C} {b j} (hj : j ∈ X.crew b) (h : ∀ N, Leaves (fun r => r.1 j = none) (network Z (.inr (.round (X.crew b) (.lock b))) N)) (N) :
    Leaves (fun r => ∃ e, r.1 = .error e ∧ j ∈ e.late) ((Firm.round (X.crew b) (.lock b)).run.serve (network Z) N) := by
  refine Passes.Giving.leaves_bind (h N) fun r e => ?_
  have m : j ∈ ({j ∈ X.crew b | r.1 j = none} : Finset p.Party) := mem_filter.2 ⟨hj, e⟩
  have ne : (Event.all { late := {j ∈ X.crew b | r.1 j = none} } : Finset p.Party).Nonempty := ⟨j, mem_union_right _ m⟩
  show Leaves _ (Prog.serve (network Z) (ExceptT.run (raise { late := {j ∈ X.crew b | r.1 j = none} } >>= fun _ => pure fun j => (r.1 j).getD default)) r.2)
  rw [raise, if_pos ne]
  exact ⟨_, rfl, m⟩
/-- **The cheaters of the played orders give no root,** so no run of the coordinator beside them reaches the order on `K` with a corrupt preparer. -/
theorem played_give_no_root {S b j} (hj : j ∈ S ∩ C) : (∀ N, Leaves (fun r => r.1 j = none) (network (Clerk.mute J C) (.inr (.round S (.lock b))) N)) ∧
    (∀ h N, Leaves (fun r => r.1 j = none) (network (Clerk.liar (J := J) C h) (.inr (.round S (.lock b))) N)) ∧
    ∀ i h N, Leaves (fun r => r.1 j = none) (network (Failing.dodger (J := J) C i h) (.inr (.round S (.lock b))) N) :=
  ⟨fun _ => Clerk.lv_bind (Clerk.gather_corrupt (v := none) hj fun _ => rfl) fun _ e => e, fun _ _ => Clerk.lv_bind (Clerk.gather_corrupt (v := none) hj fun _ => rfl) fun _ e => e,
    fun _ _ _ => Clerk.lv_bind (Clerk.gather_corrupt (v := none) hj fun _ => rfl) fun _ e => e⟩

end RobustTables.Witness
