import Consensus.Witness.Script
import Consensus.Witness.Control
import Consensus.Forensic.Statement
/-! # Forks with and without evidence

Four members on the toy suite, so f = 1, the quorum is 3 and two lists on conflicting votes name two members. Each run
is an outcome of the game with no forgery and no collision, in which two blocks at height 1 are accepted. -/
noncomputable section
namespace Consensus.Forensic.Witness
open Common Finset Consensus.Witness Consensus.Witness.Control

def G := chain 2 b0
/-- The run is an outcome of the game, holds no forgery and no collision, and forks in the first term. -/
def Forks (log : Log) : Prop :=
  (∃ n A, log ∈ (Env.closed.law (play G n A)).support) ∧ Clean G log ∧ Apart G log ∧ Split G log T0
theorem forks (steps : Log) (g : goodB real steps.reverse 2 b0 inputs = true) (r : repliesB 4 steps.reverse = true)
    (a : Accepted steps.reverse T0 b1 ∧ Accepted steps.reverse T0 b1') : Forks steps.reverse := by
  simp only [goodB, Bool.and_eq_true] at g
  refine ⟨⟨4, _, in_support steps (sound_real _ _ ▸ sound g.1.1) r⟩, clean_real _ _ ▸ clean g.1.2, apart _ g.2,
    b1, b1', a.1, a.2, fun c => ?_, fun c => ?_⟩
  all_goals exact absurd (above_height c) (by decide +kernel)

def standingB (log : Log) (T : Term) : Bool :=
  #{j ∈ range T.size | someB log T (fun i => !decide (Did log (.corrupt i))) j = false} < quorum T.size
theorem standing {log T} (h : standingB log T = true) : Standing log T := by
  refine lt_of_le_of_lt (card_le_card fun j hj => ?_) (of_decide_eq_true h)
  simp only [mem_filter, ← Bool.not_eq_true, someB_iff] at hj ⊢
  exact ⟨hj.1, fun ⟨i, a, b⟩ => hj.2 ⟨i, a, by simpa using b⟩⟩
def fullB (log : Log) : Bool := log.all fun | (.accept T _ (.attested c), _) => quorum T.size ≤ c.length | _ => true
theorem full {log T} (h : fullB log = true) : Full log T := by
  rintro x c ⟨r, m⟩
  simpa using List.all_eq_true.1 h _ m
/-- The subjects of all lists that a run shows. -/
def subjects (log : Log) : List Subject := log.flatMap fun
  | (.vote _ _ _ _ g, _) => g.lists.map (·.1) | (.accept _ h why, _) => (why.lists G h).map (·.1) | _ => []
theorem unnamed {log} (h : ((subjects log).all fun s => (subjects log).all fun s' => !conflictB s s') = true) :
    ¬ Named G log T0 := by
  have mem : ∀ {s c}, Checked G log T0 s c → s ∈ subjects log := by
    rintro s c ⟨-, -, ⟨i, j, s', g, ⟨r, m⟩, -, l⟩ | ⟨x, why, ⟨r, m⟩, l⟩⟩ <;>
      exact List.mem_flatMap.2 ⟨_, m, List.mem_map.2 ⟨_, l, rfl⟩⟩
  rintro ⟨s, c, s', c', a, b, n⟩
  obtain ⟨j, hj⟩ := card_pos.1 (lt_of_lt_of_le (by decide) n)
  simp only [mem_filter] at hj
  obtain ⟨-, _, _, -, -, e, -⟩ := hj
  have := List.all_eq_true.1 (List.all_eq_true.1 h s (mem a)) s' (mem b)
  simp [(conflictB_iff s s').2 e] at this

/-- Two keys leak. Member 0 helps to finalize a block in view 1, and member 1 helps to skip this view and to finalize a
rival in view 2. -/
def twoViews : Log := draws 4 ++ [(.launch b0, none)] ++ leaks [2, 3] ++
  votes T0 0 [0] (.notarize (proposal 0 1 0 b1)) ⟨b1, b0, []⟩ ++
  votes T0 0 [0] (.finalize (proposal 0 1 0 b1)) ⟨b1, b0, [(.notarize (proposal 0 1 0 b1), cert T0 [0, 2, 3])]⟩ ++
  votes T0 0 [1] (.nullify 0 1) ⟨b0, b0, []⟩ ++
  votes T0 0 [1] (.notarize (proposal 0 2 0 b1')) ⟨b1', b0, [(.nullify 0 1, cert T0 [1, 2, 3])]⟩ ++
  votes T0 0 [1] (.finalize (proposal 0 2 0 b1')) ⟨b1', b0, [(.notarize (proposal 0 2 0 b1'), cert T0 [1, 2, 3])]⟩ ++
  accepts T0 b1 (.finalized 0 1 0 (cert T0 [0, 2, 3])) ++ accepts T0 b1' (.finalized 0 2 0 (cert T0 [1, 2, 3]))
/-- The premises hold together with a fork on finalizations in different views. -/
theorem reached : ∃ log, Forks log ∧ Standing log T0 ∧ Full log T0 :=
  ⟨_, forks twoViews (by decide +kernel) (by decide +kernel) (by decide +kernel), standing (by decide +kernel),
    full (by decide +kernel)⟩

/-- Three keys leak, and finalize two blocks in two views. -/
def lostRun : Log := draws 4 ++ [(.launch b0, none)] ++ leaks [0, 1, 2] ++
  accepts T0 b1 (.finalized 0 1 0 (cert T0 [0, 1, 2])) ++ accepts T0 b1' (.finalized 0 2 0 (cert T0 [0, 1, 2]))
/-- Control: a quorum of leaked keys forks the term and leaves no evidence. -/
theorem lost : ∃ log, Forks log ∧ Full log T0 ∧ ¬ Named G log T0 :=
  ⟨_, forks lostRun (by decide +kernel) (by decide +kernel) (by decide +kernel), full (by decide +kernel),
    unnamed (by decide +kernel)⟩

/-- Two keys leak, and attest two blocks. -/
def shortRun : Log := draws 4 ++ [(.launch b0, none)] ++ leaks [2, 3] ++
  accepts T0 b1 (.attested (cert T0 [2, 3])) ++ accepts T0 b1' (.attested (cert T0 [2, 3]))
/-- Control: headers taken on f + 1 attestations fork a term that stands and leave no evidence on votes. -/
theorem short : ∃ log, Forks log ∧ Standing log T0 ∧ ¬ Named G log T0 :=
  ⟨_, forks shortRun (by decide +kernel) (by decide +kernel) (by decide +kernel), standing (by decide +kernel),
    unnamed (by decide +kernel)⟩

end Consensus.Forensic.Witness
