import NunatakCores.Plain.Proof.Plan
/-! # Fewer than `Q` messages are signed when an attempt is settled -/
noncomputable section
namespace NunatakCores.Plain
open Classical Finset Function Common Common.KeyOnly
variable {p : Profile} {ω : Widths} {Q : ℕ} {s : Seen p}

/-- Each signed message has a settled attempt of its own. -/
def Seen.Logged (s : Seen p) : Prop := ∃ S : Finset Name, #S = s.signed.length ∧ ∀ a ∈ S, (s.tries a).chal ≠ none
theorem Seen.Logged.start : ({} : Seen p).Logged := ⟨∅, rfl, by simp⟩
theorem Seen.Wf.entered (w : s.Wf ω Q) {a : Name} (h : (s.tries a).chal ≠ none) : (s.tries a).number ≠ none :=
  fun e => h (by rw [w.blank a e])
theorem Seen.Logged.note (w : s.Wf ω Q) (l : s.Logged) {x : Ask p} (h : s.Allows ω Q x) (r : x.Shows) : (s.note x r).Logged := by
  obtain ⟨S, c, m⟩ := l
  cases x with
  | enter a π =>
    refine ⟨S, c, fun b hb => ?_⟩
    have : b ≠ a := fun e => w.entered (m b hb) (e ▸ h.1)
    simpa only [Seen.note, update_of_ne this] using m b hb
  | settle a msg ρ =>
    have n : a ∉ S := fun e => m a e h.1
    refine ⟨insert a S, by rw [card_insert_of_notMem n, c]; rfl, fun b hb => ?_⟩
    by_cases e : b = a
    · subst e; simp [Seen.note]
    · simpa only [Seen.note, update_of_ne e] using m b ((mem_insert.1 hb).resolve_left e)
  | _ => exact ⟨S, c, m⟩
theorem Seen.Logged.room (w : s.Wf ω Q) (l : s.Logged) {a msg ρ} (h : s.Allows ω Q (.settle a msg ρ)) : s.signed.length < Q := by
  obtain ⟨S, c, m⟩ := l
  have n : a ∉ S := fun e => m a e h.1
  have num : ∀ b ∈ insert a S, ∃ k, (s.tries b).number = some k := fun b hb => Option.ne_none_iff_exists'.1 <| by
    rcases mem_insert.1 hb with rfl | hb
    · exact (w.held _ _ (h.2.1 _ (.inl rfl))).1
    · exact w.entered (m b hb)
  have := card_le_card_of_injOn (s := insert a S) (t := range Q) (fun b => (s.tries b).number.getD 0) (fun b hb => by
      obtain ⟨k, e⟩ := num b hb
      simpa [e] using (w.below b k e).trans_le w.count) (fun b hb b' hb' e => by
      obtain ⟨k, e1⟩ := num b hb
      obtain ⟨k', e2⟩ := num b' hb'
      simp only [e1, e2, Option.getD_some] at e
      exact w.unique b b' k e1 (e ▸ e2))
  rw [card_insert_of_notMem n, card_range, c] at this
  omega

/-- The forger of the shared lemma starts one attempt for each signed message. -/
theorem stepStarts : StepStarts := by
  intro p ω H expandA Q A pk
  refine Prog.Calls.map ?_
  suffices ∀ (D : Asker p (Bytes × Sig)) (s : Seen p) (O : (Name → Outcome) × ℕ), s.Wf ω Q → s.Logged →
      (D.serve (σ := Seen p × (Name → Outcome) × ℕ) (fun x s => if s.1.Allows ω Q x then
        (fun r => (some r.1, s.1.note x r.1, r.2)) <$> front ω H pk x s.1 s.2 else pure (none, s)) (s, O)).Calls
        (Sum.elim (fun _ => false) Wrapped.Prep.Ask.isAttempt) (Q - s.signed.length) from this (A pk) {} _ (.start Q) .start
  intro D
  induction D with
  | ret a => intros; trivial
  | draw l k ih => exact fun s O w l b => ih b s O w l
  | ask x k ih =>
    intro s O w l
    show Prog.Calls _ (_ >>= _) _
    dsimp only
    by_cases h : s.Allows ω Q x
    · rw [if_pos h]
      have next (r : x.Shows) (O') := ih (some r) _ O' (w.note h r) (l.note w h r)
      cases x with
      | settle a msg ν =>
        have := l.room w h
        refine ⟨Nat.zero_le _, fun _ => ⟨by show 1 ≤ Q - s.signed.length - 0; omega, fun _ => ⟨Nat.zero_le _, fun _ => ?_⟩⟩⟩
        exact (next _ _).mono (by show Q - (s.signed.length + 1) ≤ Q - s.signed.length - 0 - 1 - 0; omega)
      | early | block | release => exact next _ _
      | _ => exact fun _ => next _ _
    · rw [if_neg h]; exact ih none s O w l
end NunatakCores.Plain
