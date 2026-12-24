import RobustTables.Witness.JoinedBlame.PlayRules
import RobustTables.Proof.Passes.Foul.BudgetGiven

/-! # Blame with joined accounts: the coordinator starts -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit Bench
open Firm.Joint (Net Dossier ending noted fails Adds Gathers)
open RobustTables.Knitting (Fns Hid)
open RobustTables.Sworn (Keys)
set_option linter.unusedSectionVars false
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C}
namespace Starting
theorem ends_leaves {α : Type} {P : α → Prop} {A : J.Player C α} (h : Leaves P A) (u b) : Ends U w Q key g t (fun a _ _ => P a) A u b := fun y hy => by
  rw [run_eq] at hy
  exact Passes.Giving.leaves_law (Passes.Giving.leaves_serve h u) _ y hy
theorem key_signers (hk : KeyTest key.2) (b : Keys J.Y) : Ends U w Q key g t (fun r _ _ => r = some key.pub) (Knit.signers (J := J) (C := C) .key) (State.first J C) b := by
  have e : Knit.passed (J := J) (C := C) (Firm.signers .key) = lifted (Run.calling .key) :=
    congrArg (Prog.ask _) (funext fun r => by cases r <;> rfl)
  rw [Knit.signers, e]
  refine ends_map (ends_lifted (s := Knitting.first J C) (plain_mv id rfl) (Run.ends_mv (x := .late (.call .key fun _ => {})) fun y hy => ?_))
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
theorem joined_coordinator_starts (hk : KeyTest key.2) (Z : J.Cheats C) (next : Books p → Turn p) {c a} (e : next {} = .batch c a) (adm : Books.Admits {} X Q (.batch c a)) (n : ℕ) (b : Keys J.Y) :
    Ends U w Q key g t (fun r _ _ => ∃ x, (c, x) ∈ r.1.batches) (together Z Q next (n + 1)) (State.first J C) b := by
  rw [Knit.together, coordinator, serve_seq, order, serve_call]
  refine ends_seq ((key_given hk Z _ b).mono ?_)
  rintro ⟨_, N⟩ u b' rfl
  refine ends_leaves (P := fun r : Books p × J.Net Z.σ => ∃ x, (c, x) ∈ r.1.batches) (Passes.Giving.leaves_serve (P := fun B : Books p => ∃ x, (c, x) ∈ B.batches) ?_ _) _ _
  show Leaves _ (session key.pub Q next (n + 1) {})
  rw [Luck.Whole.session_succ]
  refine Passes.Giving.leaves_bind (P := fun B : Books p => ∃ x, (c, x) ∈ B.batches) ?_ fun B ⟨x, h⟩ => Passes.Giving.leaves_mono (batches_stay _ Q next n h) fun _ h => ⟨x, h⟩
  rw [Luck.Whole.turn, e, if_pos adm]
  exact Passes.Giving.leaves_map (Passes.Giving.leaves_true _) fun r _ => by cases r <;> exact ⟨_, List.mem_cons_self⟩

end RobustTables.Witness.Knitted
