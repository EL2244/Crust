-- Counterpart under static corruption: `MoulinMajority.Proof.EarlyFix`.
import MoulinMajority.Adaptive.Static.Proof.EarlyTable
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.Check.Early (Mix)
open scoped ENNReal
variable {G : Setup} {U : Above G} (ρ : Task G → Plan)

theorem settle_tables_id (μ : Mode G Id) (w : World G) (c : ℕ) (a : PrepRun G) (p : PreCommit G (PrepResult G)) :
    (w.settle μ c a p).2.tables = w.tables := by
  cases p with
  | send f k => rw [settle_fly]; rfl
  | fail => rw [settle_fail]; rfl
  | done κ =>
    rw [settle_done]
    generalize ({ a with result := some κ } : PrepRun G) = b
    cases h : b.transcript.sid with
    | none => rw [pass_none (h := h)]; rfl
    | some I => rw [pass_eq (h := h)]; unfold World.firstAt; split_ifs <;> rfl
  | ask x k => exact x.elim
theorem rest_tables_id (μ : Mode G Id) (c a r p f) (w₁ : World G) : (replyRest μ c a r p f w₁).2.tables = w₁.tables :=
  settle_tables_id μ w₁ c _ f
theorem moves_tables {w : World G} {x : Move G} {y : x.Reply × World G} (h : Moves ρ w x y) : w.tables <:+ y.2.tables := by
  obtain ⟨μ, rfl⟩ := h
  cases x with
  | start j t =>
    rw [answer_start]
    show w.tables <:+ (if w.Starts j t (μ.takes t j) then _ else _ : Response G × World G).2.tables
    split_ifs <;> exact List.suffix_rfl
  | abort c => rw [answer_stop]; rcases w.runs[c]? with _ | a <;> exact List.suffix_rfl
  | look => exact List.suffix_rfl
  | online x => exact List.suffix_rfl
  | reply c r p =>
    rcases hh : w.hears c r p with _ | (z | f)
    · rw [answer_reply_none ρ μ w hh]; exact List.suffix_rfl
    · obtain ⟨a, ha⟩ := hears_run hh
      rw [answer_reply_word ρ μ w ha hh]; exact List.suffix_rfl
    · obtain ⟨a, ha⟩ := hears_run hh
      rw [answer_reply ρ μ w ha hh]
      show w.tables <:+ (replyRest μ c a r p f (w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩)).2.tables
      rw [rest_tables_id]
      generalize (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G) = d
      unfold World.drawn
      rcases d.sid with _ | I
      · exact List.suffix_rfl
      · dsimp only; split_ifs
        · exact List.suffix_rfl
        · exact List.suffix_cons _ _
theorem replyRest_fixT (μ : Mode G (Laws U)) (k : ℕ) (T : Table G) : replyRest (μ.fixT k T) = replyRest μ := rfl
theorem late_table (μ : Mode G (Laws U)) (hμ : ∀ w, μ.table w = U.pick (unif (Table G))) (k : ℕ) :
    DrawsLate ρ (unif (Table G)) (k < ·.tables.length) μ (μ.fixT k) where
  stay w x y _ g m := m.trans_le (moves_tables ρ g).length_le
  mix x w s _ := by
    cases x with
    | reply c r p =>
      rcases hh : w.hears c r p with _ | (z | f)
      · have e (μ : Mode G (Laws U)) := answer_reply_none ρ μ w hh
        simp only [e]; exact .same _
      · obtain ⟨a, ha⟩ := hears_run hh
        have e (μ : Mode G (Laws U)) := answer_reply_word ρ μ w ha hh
        simp only [e]; exact .same _
      · obtain ⟨a, ha⟩ := hears_run hh
        have e (μ : Mode G (Laws U)) : answer ρ μ (.reply c r p) w =
            w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩ >>= replyRest μ c a r p f := answer_reply ρ μ w ha hh
        simp only [e, replyRest_fixT]
        exact mix_drawn μ hμ k w _ _ (rest_tables μ c a r p f) s
    | _ => exact .same _
end MoulinMajority.Adaptive
