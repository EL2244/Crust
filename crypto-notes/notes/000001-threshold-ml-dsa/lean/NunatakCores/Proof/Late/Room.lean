import NunatakCores.Proof.Plan
/-! # Fewer than `Q` messages are signed when an attempt is settled -/
noncomputable section
namespace NunatakCores
open Classical Finset Function Common Common.KeyOnly
variable {p : Profile} {Q : ℕ} {s : Seen p}

/-- Each signed message has a settled attempt of its own. -/
def Seen.Logged (s : Seen p) : Prop := ∃ S : Finset Name, #S = s.signed.length ∧ ∀ a ∈ S, (s.tries a).chal ≠ none
theorem Seen.Logged.start : ({} : Seen p).Logged := ⟨∅, rfl, by simp⟩
theorem Seen.Wf.entered (w : s.Wf Q) {a : Name} (h : (s.tries a).own ≠ none) : (s.tries a).number ≠ none :=
  fun e => h (by rw [w.blank a e])
theorem Seen.Logged.note (w : s.Wf Q) (l : s.Logged) {x : Ask p} (h : s.Allows Q x) (r : x.Shows) : (s.note x r).Logged := by
  obtain ⟨S, c, m⟩ := l
  cases x with
  | enter a π R =>
    refine ⟨S, c, fun b hb => ?_⟩
    have : b ≠ a := fun e => w.entered (w.settled b (m b hb)).1 (e ▸ h.1)
    simpa only [Seen.note, update_of_ne this] using m b hb
  | settle a msg ρ =>
    have n : a ∉ S := fun e => m a e h.2.1
    refine ⟨insert a S, by rw [card_insert_of_notMem n, c]; rfl, fun b hb => ?_⟩
    by_cases e : b = a
    · subst e; simp [Seen.note]
    · simpa only [Seen.note, update_of_ne e] using m b ((mem_insert.1 hb).resolve_left e)
  | _ => exact ⟨S, c, m⟩
theorem Seen.Logged.room (w : s.Wf Q) (l : s.Logged) {a msg ρ} (h : s.Allows Q (.settle a msg ρ)) : s.signed.length < Q := by
  obtain ⟨S, c, m⟩ := l
  have n : a ∉ S := fun e => m a e h.2.1
  have num : ∀ b ∈ insert a S, ∃ k, (s.tries b).number = some k := fun b hb => Option.ne_none_iff_exists'.1 <| w.entered <| by
    rcases mem_insert.1 hb with rfl | hb
    · exact h.1
    · exact (w.settled b (m b hb)).1
  have := card_le_card_of_injOn (s := insert a S) (t := range Q) (fun b => (s.tries b).number.getD 0) (fun b hb => by
      obtain ⟨k, e⟩ := num b hb
      simpa [e] using (w.below b k e).trans_le w.count) (fun b hb b' hb' e => by
      obtain ⟨k, e1⟩ := num b hb
      obtain ⟨k', e2⟩ := num b' hb'
      simp only [e1, e2, Option.getD_some] at e
      exact w.unique b b' k e1 (e ▸ e2))
  rw [card_insert_of_notMem n, card_range, c] at this
  omega
end NunatakCores
