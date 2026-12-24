import RobustTables.Proof.Chain.Shown.Plan
import RobustTables.Proof.Run.Count

/-! # The run for `u` with `e_u` shown early: the counts of all programs in the proof -/
noncomputable section
namespace RobustTables.Shown
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course Run
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
open Run.Note hiding calls_moved calls_host
variable {U : Sets p.Party p.f}
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem calls_moved {Q σ : Type} {R : Q → Type} {o : Q → Bool} {play : (x : X.Move) → σ → Prog Q R (x.Reply × σ)} {x : X.Move} {n : ℕ}
    (h : ∀ x' s, x'.Tries = x.Tries → (play x' s).Calls o n) (s : σ) : (shownMoved Y play x s).Calls o n := by
  unfold shownMoved; split
  · trivial
  · exact h _ _ rfl

/-- The simulator makes one call at most for each call of the adversary, of the same class. -/
theorem calls_unshown {α : Type} {P : Y.Player C α} {o : Bytes ⊕ X.Move → Bool} {o' : Y.Calls C → Bool} {n : ℕ} (hP : Law.Calls o' P n)
    (hash : ∀ z, (o (.inl z)).toNat ≤ (o' (.inl z)).toNat) (move : ∀ x x' : X.Move, x'.Tries = x.Tries → (o (.inr x')).toNat ≤ (o' (.inr (.inl x))).toNat)
    (pass : ∀ x j b K, (∀ z, x ≠ .ask z) → (o (.inr (.pass j b K))).toNat ≤ (o' (.inr (.inr x))).toNat) : Law.Calls o (unshown U P) n := by
  refine law_map (law_aside (law_map (law_serve (o := Sum.elim (Sum.elim o fun _ => false) fun _ => false) (fun z s => ?_) (law_serve (fun x s => ?_) hP _) _)))
  · rcases z with z | c | x
    · exact (Prog.Calls.call z).map
    · exact (Prog.Calls.sample _ _).map
    · exact (Prog.Calls.via (k := 0) (m := 0) (fun z => Prog.Calls.call_zero rfl _) (Prog.Calls.none _ 0)).map
  · rcases x with z | x | x
    · exact (calls_lift (calls_lift ((Prog.Calls.call _).mono (hash z)))).map
    · exact (calls_moved (fun x' _ e => (calls_lift (calls_lift ((Prog.Calls.call _).mono (move x x' e)))).map) _).map
    · have run := calls_running (U := U) (A := Two (fun _ => Out) Firm.Move.Reply) (o := Sum.elim (Sum.elim o fun _ => false) fun _ => false) (unnamed s.1.front (leaving s.2.2 (.inr (.inr x))))
        (Under.less ⟨0, 0, -s.1.e⟩ X (leaving s.2.2 (.inr (.inr x)))) s.2.1         (fun _ => rfl) (fun _ => rfl) (n := 0) x (by cases x <;> simp [Note.Covers])
      by_cases a : ∃ z, x = .ask z
      · obtain ⟨z, rfl⟩ := a
        refine (calls_leaves (b := 0) run (ask_passes _ _ _ z) fun r e => ?_).mono (Nat.zero_le _)
        obtain ⟨r, T, y⟩ := r
        obtain rfl : y = none := e
        trivial
      · refine run.bind_le (fun r => ?_) (Nat.zero_add _).le
        obtain ⟨r, T, _ | y⟩ := r
        · trivial
        · exact (calls_lift (calls_lift ((Prog.Calls.call _).mono (pass x _ _ _ fun z e => a ⟨z, e⟩)))).map.map

/-- The holders call the tools once at most for each call of the adversary. -/
theorem calls_host {α : Type} {P : Y.Player C α} {o : (Oracle X ⊕ Y.Extra C) ⊕ Y.Tool C → Bool} {o' : Y.Calls C → Bool} {n : ℕ} (hP : Law.Calls o' P n)
    (N : ℕ) (key : Key) (base : ∀ z, o (.inl (.inl z)) = false) (chain : ∀ z, o (.inl (.inr (.inl z))) = false) (words : ∀ c, o (.inr (.inl c)) = false)
    (h : ∀ x, Note.Covers o (o' (.inr (.inr x))).toNat x) (s) : Law.Calls o (P.serve (shownHost U N key) s) n := by
  have low {β : Type} (c : X.Whole β) (m : ℕ) : (lift (lift c) : Y.Over C (Oracle X) Oracle.Val β).Calls o m :=
    (calls_lift (calls_lift (calls_unmarked c base))).mono (Nat.zero_le _)
  refine law_serve (fun x s => ?_) hP _
  rcases x with z | x | x
  · exact (low _ _).map
  · exact (calls_moved (fun _ _ _ => low _ _) _).map
  · refine (calls_running _ _ _ chain words x (h x)).bind (b := 0) fun r => ?_
    obtain ⟨r, T, _ | y⟩ := r
    · trivial
    · exact (low _ _).map

/-- The simulator keeps the three counts. -/
theorem unshown_calls {α : Type} {P : Y.Player C α} {h h' m : ℕ} (c : P.Calls h h' m) : (unshown U P).Calls h h' m := by
  obtain ⟨h₁, h₂, h₃⟩ := c
  refine ⟨calls_unshown h₁ (fun _ => le_rfl) (fun _ _ _ => le_rfl) fun _ _ _ _ _ => le_rfl,
    calls_unshown h₂ (fun _ => le_rfl) (fun _ _ e => (congrArg Bool.toNat e).le) fun _ _ _ _ _ => Nat.zero_le _,
    calls_unshown h₃ (fun _ => le_rfl) (fun _ _ e => by simp [Calls.Tries, e]) fun x _ _ _ a => ?_⟩
  cases x with
  | ask z => exact absurd rfl (a z)
  | _ => exact le_rfl

theorem counts : Counts Y C U := by
  intro β α N key g P t h h' m ⟨h₁, h₂, h₃⟩
  refine ⟨law_serve (fun x s => ?_) (law_or h₂ h₃) _, ?_, ?_, ?_, ?_, ?_⟩
  · rcases x with z | x | x
    · exact (Prog.Calls.sample _ _).map
    · exact (calls_moved (fun _ _ _ => (Prog.Calls.sample _ _).map) _).map
    · refine (Prog.Calls.call_one _).bind_le (b := 0) (fun r => ?_) (by simp)
      obtain ⟨r, _ | y⟩ := r
      · trivial
      · exact (Prog.Calls.sample _ _).map.map
  all_goals
    first
      | refine calls_host h₂ N key (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun x => ?_) _
      | refine calls_host h₃ N key (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun x => ?_) _
    cases x with
    | ask z => first | exact Bool.toNat_le _ | exact le_rfl
    | reply | root | list => intros _ _ _; first | exact Bool.toNat_le _ | exact Nat.zero_le _ | exact fun _ => Bool.toNat_le _ | exact fun _ => Nat.zero_le _
    | _ => trivial

end RobustTables.Shown
