-- Counterpart under static corruption: `MoulinMajority.Proof.Invariants.ReplyLemmas`.
import MoulinMajority.Adaptive.Static.Proof.Invariants.Mate
import MoulinMajority.Adaptive.Static.Proof.Invariants.ReplyForm
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games
variable {G : Setup} {ρ : Task G → Plan} {w W : World G} {a b x : PrepRun G} {r : Broadcast G}
  {q : PreCommit G (PrepResult G)} {d : Transcript G} {j : Party G}

theorem Transcript.rid_cons {t : Task G} {l : List (Broadcast G)} (h : l ≠ []) : (⟨t, r :: l⟩ : Transcript G).sid = (⟨t, l⟩ : Transcript G).sid := by
  obtain ⟨b, l', rfl⟩ := List.exists_cons_of_ne_nil h
  simp [Transcript.sid, List.getLast?_cons_cons]
theorem Transcript.upto_rid {n : ℕ} (h : (d.upto n).past ≠ []) : (d.upto n).sid = d.sid := by
  simp only [Transcript.sid, upto] at h ⊢
  rw [List.getLast?_drop, if_neg (fun hle => h (List.drop_eq_nil_of_le hle))]
  rfl
theorem Transcript.upto_cons {t : Task G} {l : List (Broadcast G)} {n : ℕ} (h : n ≤ l.length) :
    (⟨t, r :: l⟩ : Transcript G).upto n = (⟨t, l⟩ : Transcript G).upto n := by
  simp only [upto, List.length_cons]
  rw [show l.length + 1 - n = (l.length - n) + 1 by omega, List.drop_succ_cons]
theorem Transcript.upto_length : d.upto d.past.length = d := by
  simp [upto]
theorem Transcript.gots_cons {t : Task G} {l : List (Broadcast G)} : (⟨t, r :: l⟩ : Transcript G).gots = (⟨t, l⟩ : Transcript G).gots ++ [(r, r.list)] := by
  simp [gots]
theorem Transcript.length_upto {n : ℕ} (h : n ≤ d.past.length) : (d.upto n).past.length = n := by
  simp [upto]; omega

theorem finish_fields (W : World G) (b : PrepRun G) (q : PreCommit G (PrepResult G)) :
    (finish W b q).party = b.party ∧ (finish W b q).transcript = b.transcript ∧ (finish W b q).own = b.own := by
  cases q <;> exact ⟨rfl, rfl, rfl⟩
theorem finish_log (W : World G) (b : PrepRun G) (q : PreCommit G (PrepResult G)) :
    (finish W b q).log.reverse.map (·.1) = b.log.reverse.map (·.1) ++ q.sent [] := by
  cases q <;> simp [finish]
theorem finish_get (W : World G) (b : PrepRun G) (q : PreCommit G (PrepResult G)) {n : ℕ} (h : n < b.log.length) :
    (finish W b q).log.reverse[n]? = b.log.reverse[n]? := by
  cases q <;> simp only [finish] <;> try rfl
  rw [List.reverse_cons, List.getElem?_append_left (by simpa using h)]
theorem finish_wait (W : World G) (b : PrepRun G) (q : PreCommit G (PrepResult G)) (hb : b.wait = none) : (finish W b q).wait = q.cont := by
  cases q <;> simp [finish, PartySteps.cont, hb]
theorem finish_kept (W : World G) (b : PrepRun G) (q : PreCommit G (PrepResult G)) (hb : b.result = none) {κ : PrepResult G} :
    (finish W b q).result = some κ ↔ q = .done κ := by
  cases q <;> simp [finish, hb]
theorem finish_length (W : World G) (b : PrepRun G) (q : PreCommit G (PrepResult G)) : b.log.length ≤ (finish W b q).log.length := by
  cases q <;> simp [finish]

theorem tag_mate (hw : w.Tidy ρ) {τ : Tag G} (hτ : τ ∈ w.tags) (h1 : τ.1 = j) {n : ℕ} (h2 : τ.2.1 = x.transcript.upto n) (hn : 1 ≤ n)
    (hx : n ≤ x.transcript.past.length) : (w.peerRun x.transcript j).isSome := by
  obtain ⟨z, hz, m, yy, -, -, rfl⟩ := (hw.tags τ).1 hτ
  simp only at h1 h2
  have hp : (x.transcript.upto n).past ≠ [] := by rw [← List.length_pos_iff, Transcript.length_upto hx]; omega
  have hp' : (z.transcript.upto m).past ≠ [] := h2 ▸ hp
  have e : z.transcript.sid = x.transcript.sid := by rw [← Transcript.upto_rid hp', h2, Transcript.upto_rid hp]
  have hr : z.transcript.sid.isSome := by rw [← Transcript.upto_rid hp']; exact Transcript.rid_isSome.2 hp'
  rw [(mate_iff hw.named).2 ⟨hz, h1, hr, e⟩]; rfl
end MoulinMajority.Adaptive
