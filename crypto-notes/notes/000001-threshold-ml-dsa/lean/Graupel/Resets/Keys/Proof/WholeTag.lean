import Graupel.Proof.Tamper.Late
import Graupel.Resets.Keys.Statement.Whole
/-! # The threshold is read at a start alone -/
noncomputable section
namespace Graupel.Resets.After.Whole
open Classical Finset Function Common
open Graupel.Tamper (mm mb)
open Graupel.Tamper.Release (Answered Opens Clear)
variable {E : Evaluator} {F : Primitives E} {C : Finset Party} {α β γ : Type} (n : ℕ)

/-- The state, the process and the world with the threshold n. -/
def retag (s : State E) : State E := { s with secrets := { s.secrets with T := n } }
def retagged (q : Process E) : Process E := { q with state := retag n q.state }
def raised (w : World E) : World E := ⟨w.table, fun i => retag n (w.dealt i), w.procs.map (retagged n)⟩
theorem ite_map (f : α → β) {c : Prop} {i : Decidable c} {p q : Code E α} {p' q' : Code E β} (h : p' = f <$> p) (h' : q' = f <$> q) :
    @ite _ c i p' q' = f <$> @ite _ c i p q := by split_ifs; exacts [h, h']
theorem then_map (f : α → β) {p : Code E γ} {k : γ → Code E α} {k' : γ → Code E β} (h : ∀ a, k' a = f <$> k a) :
    p >>= k' = f <$> (p >>= k) := (bind_congr h).trans (mb ..).symm
theorem value_tag (p : Secrets) : shareValue (E := E) ⟨p.id, n, p.N, p.table, p.handle, p.share, p.keys⟩ = shareValue p := by
  funext S v a k; unfold shareValue phaseShare pad coins; rfl
theorem response_tag (p : Secrets) :
    shareResponse (E := E) ⟨p.id, n, p.N, p.table, p.handle, p.share, p.keys⟩ = shareResponse p := by
  funext S r v a ⟨⟨k, c, c'⟩, l⟩; unfold shareResponse lockValues phaseShare pad coins; rfl
theorem commit_tag (p : Secrets) : commitW (E := E) ⟨p.id, n, p.N, p.table, p.handle, p.share, p.keys⟩ = commitW p := by
  funext S s r a b; unfold commitW phaseShare pad coins; dsimp only
theorem step_retag (s : State E) (r : ℕ) (x : Input) (h : ∀ t, x ≠ .start t) :
    step (retag n s) r x = (fun y => (y.1, retag n y.2)) <$> step s r x := by
  obtain ⟨p, run, batch⟩ := s
  unfold step
  dsimp only [retag]
  rw [value_tag, response_tag, commit_tag]
  generalize run r = R
  cases R <;> cases x <;> dsimp only
  any_goals rfl
  · exact (h _ rfl).elim
  · rename_i S rid I msg
    generalize batch rid = B
    rcases B with _ | _ | _ | _ <;> dsimp only
    any_goals rfl
    exact ite_map _ (then_map _ fun _ => then_map _ fun _ => then_map _ fun _ => rfl) rfl
  · exact ite_map _ rfl rfl
  · refine ite_map _ rfl (then_map _ fun o => ?_)
    cases o
    · rfl
    exact then_map _ fun _ => then_map _ fun _ => then_map _ fun _ => then_map _ fun _ => then_map _ fun _ =>
      ite_map _ (then_map _ fun _ => rfl) rfl
  · rename_i rid x
    generalize batch rid = B
    rcases B with _ | _ | _ | _ <;> dsimp only
    any_goals rfl
    exact ite_map _ (mm ..).symm rfl
  · exact ite_map _ rfl (ite_map _ rfl (then_map _ fun _ => ite_map _ rfl (then_map _ fun _ => by rw [mm]; rfl)))
  · exact ite_map _ rfl (ite_map _ rfl (then_map _ fun _ => by rw [mm]; rfl))
theorem begin_retag (s : State E) (x : Start) (h : n ≤ #x.task.signers ↔ s.secrets.T ≤ #x.task.signers) :
    begin (retag n s) x = (fun y => (y.1, retag n y.2)) <$> begin s x := by
  unfold begin
  dsimp only [retag]
  rw [if_congr (and_congr_right' (and_congr_left' h)) rfl rfl]
  exact ite_map _ (then_map _ fun _ => then_map _ fun _ => then_map _ fun _ => rfl) rfl
variable (F C) in
/-- The answers to the moves after the change. -/
abbrev late := hosting C call fun p x (u : Unit) => (·, u) <$> primitives F p.keys x
/-- A start on fewer than n signers is refused. -/
theorem late_few (w : World E) (x : Start) (h : ¬ n ≤ #x.task.signers) :
    late F C (.start x) (raised n w, ()) = pure (.refused, raised n w, ()) := by
  simp only [hosting, begin]
  split_ifs with c u
  exacts [rfl, (h u.2.1).elim, congrArg (fun w => Prog.ret (Output.refused, w, ())) (if_pos rfl)]
theorem late_raised (w : World E) (x : Move) (h : ∀ y, x = .start y → n ≤ #y.task.signers ∧ (w.dealt y.party).secrets.T ≤ n) :
    late F C x (raised n w, ()) = (fun r => (r.1, raised n r.2.1, ())) <$> late F C x (w, ()) := by
  rcases x with z | x | p | ⟨p, r, x⟩
  · rfl
  · simp only [hosting]
    split_ifs
    · rfl
    erw [begin_retag n _ x (iff_of_true (h x rfl).1 ((h x rfl).2.trans (h x rfl).1)), serve_map, mm, mm]
    refine congrArg (· <$> _) (funext fun y => ?_)
    dsimp only
    split_ifs
    · rfl
    · simp only [raised, List.map_append]; rfl
  · simp only [hosting, raised, List.getElem?_map]
    cases w.procs[p]? with
    | none => rfl
    | some q => exact congrArg (fun l => Prog.ret (Output.done, World.mk w.table _ l, ())) (List.map_append (l₂ := [q])).symm
  · simp only [hosting, raised, List.getElem?_map]
    cases w.procs[p]? with
    | none => rfl
    | some q =>
      dsimp only [Option.map_some, retagged]
      split_ifs with c
      swap; · rfl
      erw [step_retag n _ r x (by rintro t rfl; exact c), serve_map, mm, mm]
      refine congrArg (· <$> _) (funext fun y => ?_)
      simp only [List.map_set, Process.after]
      split_ifs <;> rfl
/-- No move changes the dealt states. -/
theorem late_dealt (w : World E) (x : Move) :
    late F C x (w, ()) = (fun r => (r.1, { r.2.1 with dealt := w.dealt }, ())) <$> late F C x (w, ()) := by
  rcases x with z | x | p | ⟨p, r, x⟩
  · rfl
  · simp only [hosting]
    split_ifs
    · rfl
    refine Eq.trans (congrArg (· <$> _) (funext fun y => ?_)) (mm ..).symm
    dsimp only
    split_ifs <;> rfl
  · simp only [hosting]
    cases w.procs[p]? <;> rfl
  · simp only [hosting]
    cases w.procs[p]? with
    | none => rfl
    | some q =>
      dsimp only
      split_ifs
      exacts [Eq.symm (mm ..), rfl]

/-! ## The verdict -/
theorem some_raised {w : World E} {P : Process E → Prop} : (∃ q ∈ (raised n w).procs, P q) ↔ ∃ q ∈ w.procs, P (retagged n q) := by
  simp only [raised, List.mem_map, exists_exists_and_eq_and]
theorem all_raised {w : World E} {P : Process E → Prop} : (∀ q ∈ (raised n w).procs, P q) ↔ ∀ q ∈ w.procs, P (retagged n q) := by
  simp only [raised, List.forall_mem_map]
theorem within_raised (w : World E) : (raised n w).Within C ↔ w.Within C := by
  have keeps : (raised n w).Keeps = w.Keeps := funext₂ fun _ _ => propext (some_raised n)
  have chain : (raised n w).Chain = w.Chain := funext fun _ => propext ((all_raised n).trans (forall₂_congr fun _ _ => all_raised n))
  have starts : (raised n w).procs.map (·.start) = w.procs.map (·.start) := List.map_map
  simp only [World.Within, World.Budget, World.Joined, World.Good, World.blocks, World.attempts, keeps, chain, starts, some_raised]
  rfl
theorem rule_raised {r : Rule E} (h : r ∈ [opened F C, answered F C, passed F C Answered, passed F C Opens, passed F C Clear])
    (κ w msg) : r κ (raised n w) msg ↔ r κ w msg := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [opened, answered, passed, World.Signed, some_raised] <;> rfl
end Graupel.Resets.After.Whole
