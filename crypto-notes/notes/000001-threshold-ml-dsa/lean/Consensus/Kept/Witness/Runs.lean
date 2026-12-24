import Consensus.Witness.Script
import Consensus.Witness.Control
import Consensus.Kept.Statement
/-! # Runs with and without a journal

Four members on the toy suite, and epochs of two heights. -/
noncomputable section
namespace Consensus.Kept.Witness
open Common Finset Consensus.Witness Consensus.Witness.Control

/-- The journal alone. -/
def journal : Duty Unit where
  keeps log
    | (.vote i T j s _, _) => ∀ s' g' e, Did (view log) (.vote i T j s' g') → ¬ Conflict e s' s
    | _ => True
  reads _ := []
theorem journal_fits : journal.Journal := fun _ _ _ _ _ _ _ h => h

def lift (log : Log) : Moves Unit := log.map fun x => ((x.1, ()), x.2)
theorem view_lift (log : Log) : view (lift log) = log := by simp [view, lift, Function.comp_def]
def script : List Call → Adversary Unit
  | [] => .ret ()
  | c :: cs => .ask (c, ()) fun _ => script cs
theorem can_script {D : Duty Unit} {L n z} (todo done : Log) (hs : Sound (chain L z) (todo.reverse ++ done))
    (hk : ∀ c r early, (c, r) :: early <:+ todo.reverse ++ done → D.keeps (lift early) (c, ()))
    (hr : repliesB n (todo.reverse ++ done) = true) (tr) :
    ∃ st, Can (((script (todo.map (·.1))).serve (answer D (chain L z)) (lift done)).serve (store toy n)
      ((keys done).map fun k => (k, k), tr)) (((), lift (todo.reverse ++ done)), st) := by
  induction todo generalizing done tr with
  | nil => exact ⟨_, rfl⟩
  | cons x todo ih =>
    obtain ⟨c, r⟩ := x
    rw [List.reverse_cons, List.append_assoc] at hs hk hr ⊢
    have ok : Allows D (chain L z) (lift done) (c, ()) :=
      ⟨(view_lift done).symm ▸ hs c r done (List.suffix_append _ _), hk c r done (List.suffix_append _ _)⟩
    have rp : replyB n done (c, r) = true := by
      generalize todo.reverse = l at hr
      induction l with
      | nil => exact (Bool.and_eq_true_iff.1 hr).1
      | cons _ _ ih => exact ih (Bool.and_eq_true_iff.1 hr).2
    obtain ⟨t1, h1⟩ := can_shows (n := n) (c.shows (chain L z)) (by
      rw [← shows_real, shows_eq]; simp only [List.mem_map]; rintro k ⟨x, _, rfl⟩; exact ⟨_, _, _, rfl⟩)
      ((keys done).map fun k => (k, k)) tr
    obtain ⟨t2, h2⟩ := can_act (L := L) (z := z) done c r rp t1
    obtain ⟨st, h3⟩ := ih ((c, r) :: done) hs hk hr t2
    refine ⟨st, ?_⟩
    simp only [List.map_cons, script, Prog.serve, answer, ok, if_true]
    exact can_serve_bind (a := (r, lift ((c, r) :: done))) (can_serve_bind h1 (can_serve_bind h2 rfl)) h3

theorem supported {D : Duty Unit} {L n z} (steps : Log) (hs : Sound (chain L z) steps.reverse)
    (hk : ∀ c r early, (c, r) :: early <:+ steps.reverse → D.keeps (lift early) (c, ()))
    (hr : repliesB n steps.reverse = true) :
    lift steps.reverse ∈ (Env.closed.law (play D (chain L z) n (script (steps.map (·.1))))).support := by
  obtain ⟨st, h⟩ := can_script (D := D) (n := n) steps [] (by simpa using hs) (by simpa using hk) (by simpa using hr) []
  rw [List.append_nil] at h
  exact can_law _ _ (can_bind (can_serve_bind h rfl) rfl)

def journalB (log : Log) : Call → Bool
  | .vote i T j s _ => (votesB log T j i).all fun s' => !conflictB s' s
  | _ => true
theorem kept {log c} (h : journalB log c = true) : journal.keeps (lift log) (c, ()) := by
  cases c with
  | vote i T j s g =>
    rintro s' g' e ⟨r, m⟩ hx
    rw [view_lift] at m
    have := List.all_eq_true.1 h s' (List.mem_filterMap.2 ⟨_, m, by simp⟩)
    simp [(conflictB_iff s' s).2 ⟨e, hx⟩] at this
  | _ => trivial
theorem bounded {log T} (h : manyB log T = false) : Bounded log T := by
  refine le_trans (card_le_card fun j hj => ?_) (not_lt.1 (of_decide_eq_false h))
  simp only [mem_filter, ← Bool.not_eq_true, someB_iff] at hj ⊢
  exact ⟨hj.1, fun ⟨i, a, b⟩ => hj.2 ⟨i, a, by simpa using b⟩⟩
/-- Each term in which a header was accepted has at most f corrupt members. -/
def boundedB (log : Log) : Bool := log.all fun | (.accept T _ _, _) => !manyB log T | _ => true
theorem all_bounded {log} (h : boundedB log = true) : ∀ T x, Accepted log T x → Bounded log T := by
  rintro T x ⟨w, r, m⟩
  exact bounded (by simpa using List.all_eq_true.1 h _ m)

/-- One key of each term leaks. View 1 is skipped, the turn is finalized in view 2 and attested, and the next committee
finalizes a block. -/
def steps : Log := draws 8 ++ [(.launch b0, none)] ++ leaks [3, 7] ++ votes T0 0 [0, 1, 2] (.nullify 0 1) ⟨b0, b0, []⟩ ++
  round T0 0 [0, 1, 2] [0, 1, 2] 0 2 0 b0 z1 [(.nullify 0 1, cert T0 [0, 1, 2])] ++
  accepts T0 z1 (.finalized 0 2 0 (cert T0 [0, 1, 2])) ++ attests T0 0 [0, 1, 2] z1 ++
  accepts T0 z1 (.attested (cert T0 [0, 1, 2])) ++ round T1 4 [0, 1, 2] [0, 1, 2] 1 1 0 z1 new2 ++
  accepts T1 new2 (.finalized 1 1 0 (cert T1 [0, 1, 2]))
theorem good : goodB real steps.reverse 2 b0 Control.inputs = true := by decide +kernel

/-- Under the journal a run with no forgery and no collision accepts headers in two terms, each with f corrupt members. -/
theorem run : ∃ (D : Duty Unit) (G : Setting) (n : ℕ) (A : Adversary Unit) (log : Moves Unit) (T T' : Term) (h : Header),
    D.Journal ∧ 2 ≤ G.length ∧ log ∈ (Env.closed.law (play D G n A)).support ∧ Clean G (view log) ∧ Apart G (view log) ∧
    (∀ T x, Accepted (view log) T x → Bounded (view log) T) ∧ Accepted (view log) T T'.turn ∧ Accepted (view log) T' h := by
  have g := good
  simp only [goodB, Bool.and_eq_true] at g
  have s : Sound (chain 2 b0) steps.reverse := sound_real _ _ ▸ sound g.1.1
  refine ⟨journal, chain 2 b0, 8, _, lift steps.reverse, T0, T1, new2, journal_fits, le_rfl, supported steps s
    (fun c r early he => kept (each (test := journalB) (by decide +kernel) c r early he)) (by decide +kernel), ?_⟩
  rw [view_lift]
  exact ⟨clean_real _ _ ▸ clean g.1.2, apart _ g.2, all_bounded (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- With no journal, three honest members vote for two blocks in one view. -/
def twiceSteps : Log := draws 4 ++ [(.launch b0, none)] ++ round T0 0 [0, 1, 2] [0, 1, 2] 0 1 0 b0 b1 ++
  round T0 0 [0, 1, 2] [0, 1, 2] 0 1 0 b0 b1' ++ accepts T0 b1 (.finalized 0 1 0 (cert T0 [0, 1, 2])) ++
  accepts T0 b1' (.finalized 0 1 0 (cert T0 [0, 1, 2])) ++
  [(.accuse T0 0 (.notarize (proposal 0 1 0 b1)) [0] (.notarize (proposal 0 1 0 b1')) [0], none)]

/-- Control: with no journal, a run with no leak, no forgery and no collision forks and blames an honest member. -/
theorem noJournal : ∃ (G : Setting) (n : ℕ) (A : Consensus.Adversary) (log : Log), 2 ≤ G.length ∧
    log ∈ (Env.closed.law (Consensus.play G n A)).support ∧ Clean G log ∧ Apart G log ∧ Split G log ∧ Blamed log := by
  have g : goodB real twiceSteps.reverse 2 b0 Control.inputs = true := by decide +kernel
  simp only [goodB, Bool.and_eq_true] at g
  have s : Sound (chain 2 b0) twiceSteps.reverse := sound_real _ _ ▸ sound g.1.1
  refine ⟨chain 2 b0, 4, _, _, le_rfl, in_support twiceSteps s (by decide +kernel), clean_real _ _ ▸ clean g.1.2,
    apart _ g.2, ⟨all_bounded (by decide +kernel), T0, b1, T0, b1', by decide +kernel, by decide +kernel, fun c => ?_,
      fun c => ?_⟩, T0, 0, .notarize (proposal 0 1 0 b1), [0], .notarize (proposal 0 1 0 b1'), [0], 0,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  all_goals exact absurd (above_height c) (by decide +kernel)

/-- Three keys leak and finalize a block on which nobody has voted. -/
def stolenSteps : Log := draws 4 ++ [(.launch b0, none)] ++ leaks [0, 1, 2] ++
  accepts T0 b1 (.finalized 0 1 0 (cert T0 [0, 1, 2]))

/-- Control: beyond the bound on corrupt members, a run under the journal with no forgery and no collision accepts a
header that no honest party tested. -/
theorem untested : ∃ (G : Setting) (n : ℕ) (A : Adversary Unit) (log : Moves Unit) (T : Term) (h : Header),
    log ∈ (Env.closed.law (play journal G n A)).support ∧ Clean G (view log) ∧ Apart G (view log) ∧
    Accepted (view log) T h ∧ ¬ Did (view log) (.launch h) ∧ ¬ Tested journal G log h := by
  have g : goodB real stolenSteps.reverse 2 b0 Control.inputs = true := by decide +kernel
  simp only [goodB, Bool.and_eq_true] at g
  have s : Sound (chain 2 b0) stolenSteps.reverse := sound_real _ _ ▸ sound g.1.1
  refine ⟨chain 2 b0, 4, _, lift stolenSteps.reverse, T0, b1, supported stolenSteps s
    (fun c r early he => kept (each (test := journalB) (by decide +kernel) c r early he)) (by decide +kernel), ?_, ?_, ?_,
    ?_, fun ⟨i, T, j, p, g, a, r, early, he, _⟩ => ?_⟩
  iterate 4 rw [view_lift]; first | exact clean_real _ _ ▸ clean g.1.2 | exact apart _ g.2 | decide +kernel
  have none : (lift stolenSteps.reverse).all (fun x => !x.1.1.signs) = true := by decide +kernel
  exact absurd (List.all_eq_true.1 none _ (he.subset List.mem_cons_self)) (by simp [Call.signs])

/-- The count of signing calls reads the calls: the adversary of the honest run makes 18 of them, and no fewer. -/
theorem counted : (script (steps.map (·.1))).Calls (·.1.signs) 18 ∧ ¬ (script (steps.map (·.1))).Calls (·.1.signs) 17 := by
  have count : ∀ (l : List Call) (m : ℕ), (script l).Calls (·.1.signs) m ↔ l.countP Call.signs ≤ m := by
    intro l
    induction l with
    | nil => simp [script, Prog.Calls]
    | cons c l ih =>
      intro m
      simp only [script, Prog.Calls, ih, forall_const, List.countP_cons]
      cases c.signs <;> simp <;> omega
  rw [count, count]
  decide +kernel

end Consensus.Kept.Witness
