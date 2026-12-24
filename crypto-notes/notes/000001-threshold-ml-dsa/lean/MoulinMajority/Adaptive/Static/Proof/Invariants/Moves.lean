-- Counterpart under static corruption: `MoulinMajority.Proof.Invariants.Moves`.
import MoulinMajority.Adaptive.Static.Proof.Invariants.ReplyNext
import MoulinMajority.Adaptive.Static.Proof.Invariants.Start
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games
variable {G : Setup} {ρ : Task G → Plan} {w : World G}

theorem sane_reply (hG : G.Ok) (hw : w.Sane ρ) (μ : Mode G Id) (c : ℕ) (r : Broadcast G) (p : Private G) :
    (answer ρ μ (.reply c r p) w).2.Sane ρ := by
  rcases hh : w.hears c r p with _ | (x | q)
  · rw [answer_reply_none ρ μ w hh]; exact hw
  · obtain ⟨a, ha⟩ := hears_inl hh
    rw [answer_reply_word ρ μ w ha hh]; exact sane_quiet hw ha
  · obtain ⟨a, T⟩ := takes_of_hears hw.toTidy hh
    rw [answer_reply_id μ T.get hh]
    obtain ⟨I, hI⟩ : ∃ I, (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I :=
      Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 (List.cons_ne_nil _ _))
    obtain ⟨d1, d2, d3, d4⟩ := drawn_form μ (w := w) ⟨a.transcript.task, r :: a.transcript.past⟩ I hI
    refine sane_next hG hw T d1 d2 d3 ?_ ⟨I, hI, ?_⟩ ?_ (fun hd => if_neg hd) μ
    · rcases d4 with ⟨e, -⟩ | ⟨hn, T0, e⟩
      · exact .inl e
      · exact .inr ⟨I, T0, hn, e⟩
    · rcases d4 with ⟨e, hl⟩ | ⟨hn, T0, e⟩
      · rw [e]; exact hl
      · rw [e]; simp [List.lookup]
    · intro hne
      rcases d4 with ⟨e, -⟩ | ⟨hn, T0, e⟩
      · exact absurd e hne
      · by_contra hp
        have f := hw.runs c a T.get
        obtain ⟨I0, e0, hl0⟩ := World.index_isSome_iff.1 (f.mate hp).2
        rw [Transcript.rid_cons hp] at hI
        have : I0 = I := Option.some.inj (e0.symm.trans hI)
        subst this; rw [hn] at hl0; simp at hl0

theorem sane_move (hG : G.Ok) (hw : w.Sane ρ) (μ : Mode G Id) (x : Move G) : (answer ρ μ x w).2.Sane ρ := by
  cases x with
  | start j t =>
    rw [answer_start]
    show (if w.Starts j t (μ.takes t j) then ((.sent {}, w.begun ρ j t) : Response G × World G) else (.quiet, w)).2.Sane ρ
    split_ifs with hs
    · exact sane_begun hw hs
    · exact hw
  | reply c r p => exact sane_reply hG hw μ c r p
  | abort c =>
    rw [answer_stop]
    rcases ha : w.runs[c]? with _ | a
    · exact hw
    · exact sane_quiet hw ha
  | look => exact hw
  | online x => exact hw

theorem sane_empty : (World.empty : World G).Sane ρ := by
  refine ⟨⟨fun c a h => by simp [World.empty] at h, ⟨by simp [World.empty], by simp [World.empty], fun t => by simp [World.empty]⟩,
    by simp [World.empty], fun τ => by simp [World.empty], by simp [World.empty]⟩, fun a h => by simp [World.empty] at h⟩
end MoulinMajority.Adaptive
