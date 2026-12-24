import Graupel.Resets.Proof.MirrorSoundStep
/-! # Graupel under copies: a move of the game on random functions, as an equation on the world and the lists -/
noncomputable section
namespace Graupel.Resets
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
variable {E : Evaluator} {α : Type}

/-! ## The lists -/
namespace Notes
/-- The lists after the calls of p, with the answers g. -/
def run (n : Notes E) (g : (x : Call E) → x.Ans) (p : Code E α) : Notes E := (asked g p).foldr (fun z n => n.after z (g z)) n
/-- Each list of n is a part of the list of n'. -/
structure Le (n n' : Notes E) : Prop where (hashed : n.hashed ⊆ n'.hashed) (sealed : n.sealed ⊆ n'.sealed) (drawn : n.drawn ⊆ n'.drawn)
theorem Le.refl (n : Notes E) : n.Le n := ⟨.refl _, .refl _, .refl _⟩
theorem Le.trans {a b c : Notes E} (h : a.Le b) (h' : b.Le c) : a.Le c := 
  ⟨List.Subset.trans h.1 h'.1, List.Subset.trans h.2 h'.2, List.Subset.trans h.3 h'.3⟩
theorem after_eq (n : Notes E) (x y) : n.after x y = let k := after ⟨[], [], []⟩ x y
    ⟨k.hashed ++ n.hashed, k.sealed ++ n.sealed, k.drawn ++ n.drawn⟩ := by
  rcases x with z | z | ⟨j, _ | _ | ⟨_, _, u, _⟩⟩
  · cases z <;> rfl
  · rfl
  · rfl
  · rfl
  · cases u <;> rfl
theorem le_after (n : Notes E) (x y) : n.Le (n.after x y) := by
  rw [after_eq]; exact ⟨List.subset_append_right .., List.subset_append_right .., List.subset_append_right ..⟩
theorem new_after (n : Notes E) (x y) : (after ⟨[], [], []⟩ x y).Le (n.after x y) := by
  rw [after_eq n]; exact ⟨List.subset_append_left .., List.subset_append_left .., List.subset_append_left ..⟩
variable (n : Notes E) (g : (x : Call E) → x.Ans) (p : Code E α)
theorem le_run : n.Le (n.run g p) := by
  unfold run
  induction asked g p with
  | nil => exact .refl _
  | cons z l ih => exact ih.trans (le_after ..)
/-- The lists hold each call of the code. -/
theorem new_run : ∀ z ∈ asked g p, (after ⟨[], [], []⟩ z (g z)).Le (n.run g p) := by
  unfold run
  induction asked g p with
  | nil => nofun
  | cons z l ih => exact List.forall_mem_cons.2 ⟨new_after .., fun y m => (ih y m).trans (le_after ..)⟩
end Notes
theorem eval_noting (F : Primitives E) (C) (cell : (z : Cell) → z.Ans) (q : Secrets) (p : Code E α) (n : Notes E) :
    eval cell (p.serve (noting F C q) n) =
      (eval (fun x => eval cell (answers F C q x)) p, n.run (fun x => eval cell (answers F C q x)) p) := by
  induction p generalizing n with
  | ret a => rfl
  | draw p k ih => exact ih _ n
  | ask z k ih =>
    refine (eval_bind cell (noting F C q z n) _).trans ?_
    rw [noting, eval_map, ih]
    simp only [Notes.run, asked, List.foldr_append]
    rfl

namespace Mirror.Scene
variable (G : Scene E) {s : Real E}

/-! ## Moves -/
theorem left_oracle (z) : G.left (.oracle z) s = (G.D.oracle z, s) := rfl
theorem left_start (h : s.world.dealt = G.dealt) (x : Start) : G.left (.start x) s = if x.party ∈ G.C then (.refused, s) else
    let c := begin (G.dealt x.party) x; let y := eval (G.code x.party) c
    (y.1, ⟨if y.1 = .refused then s.world else { s.world with procs := s.world.procs ++ [⟨x, y.2, []⟩] },
      s.notes.run (G.code x.party) c, s.msgs⟩) := by
  simp only [left, host, hosting, eval_map]
  by_cases c : x.party ∈ G.C
  · rw [if_pos c, if_pos c]; rfl
  · rw [if_neg c, if_neg c, eval_map, eval_noting, h]; rfl
theorem left_copy (p : ℕ) : G.left (.copy p) s = s.world.procs[p]?.elim (.refused, s) fun q =>
    (.done, ⟨{ s.world with procs := s.world.procs ++ [q] }, s.notes, s.msgs⟩) := by
  simp only [left, host, hosting, eval_map, eval_pure]
  cases s.world.procs[p]? <;> rfl
/-- The message of a request to sign. -/
def _root_.Graupel.Input.message : Input → List Bytes | .sign _ _ _ msg => [msg] | _ => []
theorem left_msgs (p r x) : (G.left (.feed p r x) s).2.msgs = x.message ++ s.msgs := by
  simp only [left, host, eval_map]
  cases x <;> rfl
theorem left_feed {p r x q} (e : s.world.procs[p]? = some q) (sec : q.state.secrets = G.sec q.start.party)
    (t : Takes (q.past.map (·.run)) r x) : G.left (.feed p r x) s = let c := step q.state r x; let y := eval (G.code q.start.party) c
    (y.1, ⟨{ s.world with procs := s.world.procs.set p (q.after r x y) }, s.notes.run (G.code q.start.party) c, x.message ++ s.msgs⟩) := by
  rw [← G.left_msgs p r]
  simp only [left, host, hosting, eval_map, e, if_pos t, eval_noting, sec]
  rfl
theorem left_idle {p r x} (h : ∀ q ∈ s.world.procs[p]?, ¬ Takes (q.past.map (·.run)) r x) :
    G.left (.feed p r x) s = (.refused, ⟨s.world, s.notes, x.message ++ s.msgs⟩) := by
  rw [← G.left_msgs p r]
  cases e : s.world.procs[p]? with
  | none => simp only [left, host, hosting, eval_map, e]; rfl
  | some q => simp only [left, host, hosting, eval_map, e, if_neg (h q e)]; rfl

/-! ## Step B1 on a supplied string -/
theorem code_coins {j} (h : j ∉ G.C) (z u x) : G.code j (.prf j (.coins j z u x)) = G.D.rd ⟨j, z, u, x⟩ := by
  simp only [code, answers, keyed, if_neg h]
  show G.D.cell (.inr ((min j j, max j j), .coins j z u x)) = _
  rw [min_self, max_self]
  exact if_pos rfl
/-- The test of step B1. -/
def Admits (x : Start) : Prop := x.party ∈ x.task.signers ∧ G.T ≤ #x.task.signers ∧ ∀ k ∈ x.task.signers, k.val < G.N
theorem begin_no {x} (h : ¬ G.Admits x) : begin (G.dealt x.party) x = pure (.refused, G.dealt x.party) := if_neg h
theorem begin_yes {x} (c : x.party ∉ G.C) (h : G.Admits x) : let p := begin (G.dealt x.party) x
    eval (G.code x.party) p = (.coinCommitment (G.commit x),
      (G.dealt x.party).put 0 (.coinCommitted x.task x.string (G.P.tid x.task) (G.opC x) (G.commit x))) ∧
    asked (G.code x.party) p = [.oracle (.coinCommit (G.P.tid x.task) x.party (G.opC x)),
      .prf x.party (.coins x.party x.string .coinOpener ⟨G.P.tid x.task, 0, 0⟩), .hash (.task G.P.handle x.task)] := by
  have e : eval (G.code x.party) (coins (G.dealt x.party).secrets x.string .coinOpener ⟨G.P.tid x.task, 0, 0⟩) = G.opC x :=
    G.code_coins c ..
  simp only [begin]
  erw [if_pos h]
  rw [commit, ← e]
  exact ⟨rfl, rfl⟩
theorem begin_noted {x} (c : x.party ∉ G.C) (h : G.Admits x) (n : Notes E) :
    G.Noted (n.run (G.code x.party) (begin (G.dealt x.party) x)) x := by
  have k := n.new_run (G.code x.party) (begin (G.dealt x.party) x)
  rw [(G.begin_yes c h).2] at k
  simp only [List.forall_mem_cons] at k
  refine ⟨k.2.2.1.1 (List.mem_singleton_self _), k.2.1.3 ?_, k.1.2 (List.mem_singleton_self _)⟩
  exact List.mem_singleton.2 (congrArg _ (G.code_coins c ..).symm)
theorem Noted.mono {G : Scene E} {n n' : Notes E} {x} (h : G.Noted n x) (l : n.Le n') : G.Noted n' x := ⟨l.1 h.1, l.3 h.2.1, l.2 h.2.2⟩

/-! ## A process as a function of its start and its inputs -/
theorem start_after (q : Process E) (r x y) : (q.after r x y).start = q.start := by unfold Process.after; split_ifs <;> rfl
theorem suffix_after (q : Process E) (r x y) : q.past <:+ (q.after r x y).past := by
  unfold Process.after; split_ifs
  exacts [List.suffix_rfl, List.suffix_cons ..]
theorem takes_ne {used r x} (h : Takes used r x) (t) : x ≠ .start t := by rintro rfl; exact h
theorem replay_past (x : Start) {l l'} (h : l <:+ l') : (G.replay x l).past <:+ (G.replay x l').past := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | nil => exact List.suffix_rfl
  | cons y k ih =>
    refine ih.trans ?_
    simp only [List.cons_append, replay]
    split_ifs
    exacts [suffix_after .., List.suffix_rfl]
theorem replay_tidy {x : Start} (c : x.party ∉ G.C) : ∀ l, Tidy x.party (G.commit x) (G.replay x l).state (G.replay x l).past
  | [] => by
    have o : Orderly ([] : List (Event E)) := ⟨nofun, nofun, nofun, nofun⟩
    simp only [replay]
    by_cases h : G.Admits x
    · rw [(G.begin_yes c h).1]
      have z {r R} (e : ((G.dealt x.party).put 0 R).run r ≠ .idle) : r = 0 := by
        by_contra q; exact e (update_of_ne q ..)
      refine ⟨rfl, fun r a => ⟨z (by intro e; rw [e] at a; exact a), fun _ => rfl⟩, fun r _ _ _ _ _ a => ⟨?_, nofun⟩, nofun, nofun,
        fun _ _ _ _ _ _ _ _ => nofun, fun _ _ _ _ _ _ => nofun, nofun, o⟩
      obtain rfl := z (by rw [a]; nofun)
      cases a; rfl
    · rw [G.begin_no h]
      exact ⟨rfl, nofun, nofun, nofun, nofun, nofun, nofun, nofun, o⟩
  | y :: l => by
    have ih := replay_tidy c l
    simp only [replay, Process.after]
    split_ifs with t n
    exacts [ih, ih.step t (went _ _ _ (takes_ne t)) n, ih]
theorem replay_after {q : Process E} (h : q = G.replay q.start q.history) {r x} (t : Takes (q.past.map (·.run)) r x) :
    let p := q.after r x (eval (G.code q.start.party) (step q.state r x)); p = G.replay p.start p.history := by
  intro p
  by_cases n : (eval (G.code q.start.party) (step q.state r x)).1 = .refused
  · have e : p = q := if_pos n
    rw [e]; exact h
  · have e : p.history = (r, x) :: q.history := by simp only [p, Process.after, if_neg n, Process.history, List.map_cons]
    rw [e, start_after, replay]
    simp only [← h, if_pos t, p]
end Mirror.Scene
end Graupel.Resets
