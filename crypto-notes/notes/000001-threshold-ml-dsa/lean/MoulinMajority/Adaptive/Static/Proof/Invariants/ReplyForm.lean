-- Counterpart under static corruption: `MoulinMajority.Proof.Invariants.ReplyForm`.
import MoulinMajority.Adaptive.Static.Proof.FlowMove
import MoulinMajority.Adaptive.Static.Proof.Packed.SizeForms
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games
variable {G : Setup} {ρ : Task G → Plan} {w W : World G} {c : ℕ} {a b : PrepRun G} {r : Broadcast G} {p : Private G}
variable (μ : Mode G Id)

def finish (W : World G) (b : PrepRun G) : PreCommit G (PrepResult G) → PrepRun G
  | .send s k => { b with wait := some k, log := (s, s.body (W.own b)) :: b.log }
  | .done κ => { b with result := some κ }
  | _ => b
def addedTags (W : World G) (b : PrepRun G) : PreCommit G (PrepResult G) → List (Tag G)
  | .send s _ => if b.party ∈ s.echo then [(b.party, b.transcript, (s.body (W.own b)).entry)] else []
  | _ => []
theorem settle_form (q : PreCommit G (PrepResult G)) : (W.settle μ c b q).2.runs = W.runs.set c (finish W b q) ∧
    (W.settle μ c b q).2.tables = W.tables ∧ (W.settle μ c b q).2.tags = addedTags W b q ++ W.tags ∧
    ((W.settle μ c b q).2.committed = W.committed ∧ (∀ κ I, q = .done κ → b.transcript.sid = some I → (W.committed.lookup I).isSome) ∨
      ∃ κ I v, q = .done κ ∧ b.transcript.sid = some I ∧ W.committed.lookup I = none ∧
      (W.settle μ c b q).2.committed = W.committed ++ [(I, v)]) := by
  cases q with
  | send s k =>
    refine ⟨rfl, rfl, ?_, .inl ⟨rfl, fun _ _ e => by cases e⟩⟩
    simp only [World.settle, Run.send, addedTags]
    split_ifs <;> rfl
  | done κ =>
    rw [settle_done]
    rcases hI : ({ b with result := some κ } : PrepRun G).transcript.sid with _ | I
    · rw [pass_none (h := hI)]
      exact ⟨rfl, rfl, rfl, .inl ⟨rfl, fun _ I' _ e => by cases e⟩⟩
    · rw [pass_eq (h := hI)]
      simp only [World.firstAt]
      by_cases hl : (W.committed.lookup I).isSome = true
      · simp only [if_pos hl]
        refine ⟨rfl, rfl, rfl, .inl ⟨rfl, fun κ' I' e e' => ?_⟩⟩
        cases e'; exact hl
      · simp only [if_neg hl]
        have hn : W.committed.lookup I = none := by
          rcases e : W.committed.lookup I with _ | v
          · rfl
          · rw [e] at hl; simp at hl
        exact ⟨rfl, rfl, rfl, .inr ⟨κ, I, _, rfl, by first | exact hI | rfl, hn, rfl⟩⟩
  | fail => exact ⟨rfl, rfl, rfl, .inl ⟨rfl, fun _ _ e => by cases e⟩⟩
  | ask x k => exact x.elim
theorem drawn_form (d : Transcript G) (I : SessionId G) (hI : d.sid = some I) : (w.drawn μ d).runs = w.runs ∧ (w.drawn μ d).tags = w.tags ∧
    (w.drawn μ d).committed = w.committed ∧ ((w.drawn μ d).tables = w.tables ∧ ((w.tables.lookup I).isSome) ∨
      w.tables.lookup I = none ∧ ∃ T, (w.drawn μ d).tables = (I, T) :: w.tables) := by
  simp only [World.drawn, hI]
  by_cases hl : (w.tables.lookup I).isSome = true
  · simp only [if_pos hl]; exact ⟨rfl, rfl, rfl, .inl ⟨rfl, hl⟩⟩
  · simp only [if_neg hl]
    have hn : w.tables.lookup I = none := by
      rcases e : w.tables.lookup I with _ | v
      · rfl
      · rw [e] at hl; simp at hl
    exact ⟨rfl, rfl, rfl, .inr ⟨hn, _, rfl⟩⟩
theorem answer_reply_id {q : PreCommit G (PrepResult G)} (ha : w.runs[c]? = some a) (h : w.hears c r p = some (.inr q)) :
    answer ρ μ (.reply c r p) w = (w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩).settle μ c
      (heard a r p (if Draws a then μ.dither (w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩) (took a r) else a.own.2)) q :=
  answer_reply ρ μ w ha h
end MoulinMajority.Adaptive
