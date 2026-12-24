-- Counterpart under static corruption: `MoulinMajority.Proof.EarlyGrow`.
import MoulinMajority.Adaptive.Static.Proof.EarlyTable
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (ρ : Task G → Plan)

def EarlyGrows (w w' : World G) : Prop := w.tables <:+ w'.tables ∧ ∀ (i : ℕ) (a : PrepRun G), w.runs[i]? = some a →
  ∃ b : PrepRun G, w'.runs[i]? = some b ∧ b.party = a.party ∧ b.transcript.task = a.transcript.task ∧ a.transcript.past <:+ b.transcript.past
theorem EarlyGrows.refl (w : World G) : EarlyGrows w w := ⟨List.suffix_rfl, fun _ a h => ⟨a, h, rfl, rfl, List.suffix_rfl⟩⟩
theorem early_grows_set {w w' : World G} {c : ℕ} {a b : PrepRun G} (ht : w.tables <:+ w'.tables) (hc : w.runs[c]? = some a)
    (hr : w'.runs = w.runs.set c b) (h1 : b.party = a.party) (h2 : b.transcript.task = a.transcript.task) (h3 : a.transcript.past <:+ b.transcript.past) :
    EarlyGrows w w' := by
  refine ⟨ht, fun i a' h => ?_⟩
  by_cases e : c = i
  · subst e
    rw [hc] at h; cases h
    have hl : c < w.runs.length := (List.getElem?_eq_some_iff.1 hc).1
    exact ⟨b, by rw [hr]; simp [hl], h1, h2, h3⟩
  · exact ⟨a', by rw [hr, List.getElem?_set_ne e]; exact h, rfl, rfl, List.suffix_rfl⟩
theorem pass_id (μ : Mode G Id) (w : World G) (b : PrepRun G) (κ : PrepResult G) :
    (w.commit μ b κ).2.runs = w.runs ∧ (w.commit μ b κ).2.tables = w.tables := by
  cases h : b.transcript.sid with
  | none => rw [pass_none (h := h)]; exact ⟨rfl, rfl⟩
  | some I => rw [pass_eq (h := h)]; unfold World.firstAt; split_ifs <;> exact ⟨rfl, rfl⟩
theorem settle_id (μ : Mode G Id) (w : World G) (c : ℕ) (b : PrepRun G) (p : PreCommit G (PrepResult G)) :
    ∃ b', b'.party = b.party ∧ b'.transcript = b.transcript ∧ (w.settle μ c b p).2.runs = w.runs.set c b' ∧ (w.settle μ c b p).2.tables = w.tables := by
  cases p with
  | send f k => exact ⟨{ b with wait := some k, log := (f, f.body (w.own b)) :: b.log }, rfl, rfl, by rw [settle_fly]; rfl, by rw [settle_fly]; rfl⟩
  | fail => exact ⟨b, rfl, rfl, by rw [settle_fail]; rfl, by rw [settle_fail]; rfl⟩
  | done κ =>
    refine ⟨{ b with result := some κ }, rfl, rfl, ?_, ?_⟩
    · rw [settle_done]; exact (pass_id μ _ _ κ).1
    · rw [settle_done]; exact (pass_id μ _ _ κ).2
  | ask x k => exact x.elim
theorem drawn_id (μ : Mode G Id) (w : World G) (d : Transcript G) : w.tables <:+ (w.drawn μ d).tables ∧ (w.drawn μ d).runs = w.runs := by
  unfold World.drawn
  rcases d.sid with _ | I
  · exact ⟨List.suffix_rfl, rfl⟩
  · dsimp only; split_ifs
    · exact ⟨List.suffix_rfl, rfl⟩
    · exact ⟨List.suffix_cons _ _, rfl⟩
theorem moves_grows {w : World G} {x : Move G} {y : x.Reply × World G} (h : Moves ρ w x y) : EarlyGrows w y.2 := by
  obtain ⟨μ, rfl⟩ := h
  cases x with
  | start j t =>
    rw [answer_start]
    show EarlyGrows w (if w.Starts j t (μ.takes t j) then _ else _ : Response G × World G).2
    split_ifs
    · refine ⟨List.suffix_rfl, fun i a h => ⟨a, ?_, rfl, rfl, List.suffix_rfl⟩⟩
      show (w.runs ++ _)[i]? = some a
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
    · exact EarlyGrows.refl w
  | abort c =>
    rw [answer_stop]
    rcases hc : w.runs[c]? with _ | a
    · exact EarlyGrows.refl w
    · exact early_grows_set List.suffix_rfl hc rfl rfl rfl List.suffix_rfl
  | look => exact EarlyGrows.refl w
  | online x => exact EarlyGrows.refl w
  | reply c r p =>
    rcases hh : w.hears c r p with _ | (z | f)
    · rw [answer_reply_none ρ μ w hh]; exact EarlyGrows.refl w
    · obtain ⟨a, ha⟩ := hears_run hh
      rw [answer_reply_word ρ μ w ha hh]; exact early_grows_set List.suffix_rfl ha rfl rfl rfl List.suffix_rfl
    · obtain ⟨a, ha⟩ := hears_run hh
      rw [answer_reply ρ μ w ha hh]
      show EarlyGrows w (replyRest μ c a r p f (w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩)).2
      obtain ⟨d1, d2⟩ := drawn_id μ w ⟨a.transcript.task, r :: a.transcript.past⟩
      obtain ⟨b', h1, h2, h3, h4⟩ := settle_id μ (w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩) c
        (heard a r p (if Draws a then μ.dither (w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩) (took a r) else a.own.2)) f
      refine early_grows_set (b := b') (h4.symm ▸ d1) ha (h3.trans (by rw [d2])) h1 (by rw [h2]; rfl) (by rw [h2]; exact List.suffix_cons _ _)
end MoulinMajority.Adaptive
