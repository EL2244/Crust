-- Counterpart under static corruption: `MoulinMajority.Proof.Invariants.ReplyTakes`.
import MoulinMajority.Adaptive.Static.Proof.Invariants.Run
import MoulinMajority.Adaptive.Static.Proof.Invariants.Take
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games
variable {G : Setup} {ρ : Task G → Plan} {w : World G} {c : ℕ} {a : PrepRun G} {r : Broadcast G} {p : Private G}
  {q : PreCommit G (PrepResult G)}

structure Takes (ρ : Task G → Plan) (w : World G) (c : ℕ) (a : PrepRun G) (r : Broadcast G) (p : Private G)
    (q : PreCommit G (PrepResult G)) : Prop where
  get : w.runs[c]? = some a
  step : ∃ s k bd, a.wait = some k ∧ (steps ρ a).after a.transcript.gots = .send s k ∧ a.log.head? = some (s, bd) ∧ q = k r r.list ∧
    a.Clears w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) p s bd r.list
  nonce : a.transcript.past.length = 0 → r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length

theorem Takes.after (T : Takes ρ w c a r p q) : (steps ρ a).after (a.transcript.gots ++ [(r, r.list)]) = q := by
  obtain ⟨s, k, bd, -, h, -, e, -⟩ := T.step
  rw [PartySteps.after_append, h, PartySteps.after_fly_cons, PartySteps.after_nil, e]
theorem log_length (hw : w.Tidy ρ) (ha : w.runs[c]? = some a) {s k} (h : (steps ρ a).after a.transcript.gots = .send s k) :
    a.log.length = a.transcript.past.length + 1 := by
  have := congrArg List.length (hw.runs c a ha).sent
  rw [List.length_map, List.length_reverse, PartySteps.length_sent_of_fly h, Transcript.length_gots] at this
  exact this

theorem takes_of_hears (hw : w.Tidy ρ) (h : w.hears c r p = some (.inr q)) : ∃ a, Takes ρ w c a r p q := by
  obtain ⟨a, ha, ht, hn⟩ := hears_inr.1 h
  obtain ⟨k, s, bd, hk, hl, hc, e⟩ := take_inr.1 ht
  have f := hw.runs c a ha
  obtain ⟨s0, h0⟩ := f.wait k hk
  have hlen := log_length hw ha h0
  have hrev : a.log.reverse[a.transcript.past.length]? = some (s, bd) := by
    rw [List.getElem?_reverse (by omega), show a.log.length - 1 - a.transcript.past.length = 0 by omega, ← List.head?_eq_getElem?, hl]
  obtain ⟨-, k', hk'⟩ := log_flight hw ha hrev
  have hsp : s.spread = false := (member_flight hk').1
  have hs0 : s0 = s := by
    have e1 := PartySteps.getLast_sent h0
    rw [← f.sent, List.getLast?_map, List.getLast?_reverse, hl] at e1
    simp at e1; exact e1.symm
  subst hs0
  simp only [hsp, Bool.false_eq_true, if_false] at hc e
  exact ⟨a, ⟨ha, ⟨s0, k, bd, hk, h0, hl, e, hc⟩, hn⟩⟩
end MoulinMajority.Adaptive
