import MoulinMajority.Proof.Findings.Fixed
import MoulinMajority.Proof.Soundness.DrawShape
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup}

def Jinv (I : SessionId G) (m : CoordRuns G) (w : World G) : Prop :=
  w.Sane Task.plan ∧ (w.tables.lookup I).isSome ∧ ∀ j n, I.2.1 j = some (.inl n) → n ∈ m.prep

theorem rid_nonce {w : World G} (hw : w.Sane Task.plan) {c' : ℕ} {a : PrepRun G} (ha : w.runs[c']? = some a) {I : SessionId G}
    {r : Broadcast G} (hne : a.transcript.past ≠ []) (hrid : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I) :
    I.2.1 a.party = some (.inl c') := by
  have hf := hw.runs c' a ha
  obtain ⟨r1, hr1⟩ : ∃ r1, a.transcript.past.getLast? = some r1 := by
    rcases e : a.transcript.past.getLast? with _ | r1
    · exact absurd (List.getLast?_eq_none_iff.1 e) hne
    · exact ⟨r1, rfl⟩
  have hn1 := (hf.nonce r1 hr1).1
  have hseat : a.party ∈ a.transcript.task.parties ∪ a.transcript.task.receivers := (Finset.mem_sdiff.1 hf.task.2).1
  simp only [Transcript.sid, List.getLast?_cons, hr1, Option.getD_some, Option.map_some, Option.some.injEq] at hrid
  rw [← hrid]
  simp [hseat, hn1]

theorem rid_nonce_own {w : World G} (hw : w.Sane Task.plan) {c' : ℕ} {a : PrepRun G} (ha : w.runs[c']? = some a)
    {I : SessionId G} (hne : a.transcript.past ≠ []) (hrid : a.transcript.sid = some I) : I.2.1 a.party = some (.inl c') := by
  have hf := hw.runs c' a ha
  obtain ⟨r1, hr1⟩ : ∃ r1, a.transcript.past.getLast? = some r1 := by
    rcases e : a.transcript.past.getLast? with _ | r1
    · exact absurd (List.getLast?_eq_none_iff.1 e) hne
    · exact ⟨r1, rfl⟩
  have hn1 := (hf.nonce r1 hr1).1
  have hseat : a.party ∈ a.transcript.task.parties ∪ a.transcript.task.receivers := (Finset.mem_sdiff.1 hf.task.2).1
  simp only [Transcript.sid, hr1, Option.map_some, Option.some.injEq] at hrid
  rw [← hrid]
  simp [hseat, hn1]

theorem liar_safe {I : SessionId G} {m : CoordRuns G} {w : World G} (hJ : Jinv I m w) {x : Move G} (hx : ¬ m.Holds x) :
    SafeMove I w x := by
  cases x with
  | reply c' r p =>
    intro a ha hrid
    by_cases h0 : a.transcript.past = []
    · exact ⟨h0, hJ.2.1⟩
    · exact absurd (hJ.2.2 a.party c' (rid_nonce hJ.1 ha h0 hrid)) hx
  | abort c' =>
    intro a ha hrid
    have hne : a.transcript.past ≠ [] := by intro e; simp [Transcript.sid, e] at hrid
    exact hx (hJ.2.2 a.party c' (rid_nonce_own hJ.1 ha hne hrid))
  | _ => trivial

theorem hz_fine {w : World G} (hw : w.Sane Task.plan) {c : ℕ} {a : PrepRun G} (hc : w.runs[c]? = some a) :
    w.Fine Task.plan c a := hw.runs c a hc

theorem first_nonce {w : World G} {c : ℕ} {r : Broadcast G} {p : Private G} {a : PrepRun G} (hc : w.runs[c]? = some a)
    (h0 : a.transcript.past = []) {kk : PreCommit G (PrepResult G)} (hh : w.hears c r p = some (.inr kk)) : r.nonces a.party = .inl c := by
  rcases hy : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with _ | y
  · simp [World.hears, hc, hy] at hh
  · have h' : (if a.transcript.past.length = 0 ∧ ¬ (r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length)
        then (.inl .quiet : Response G ⊕ PreCommit G (PrepResult G)) else y) = .inr kk := by simpa [World.hears, hc, hy] using hh
    by_contra hne
    rw [if_pos ⟨by simp [h0], fun h => hne h.1⟩] at h'
    cases h'

theorem liar_absent (g : Oracles) (hρ : Fitting (G := G) Task.plan) (keeps : Keeps) (hG : G.Ok) {I : SessionId G} {m : CoordRuns G}
    {z : St (later G g)} (hw : z.1.Sane Task.plan) (hJ : ∀ j n, I.2.1 j = some (.inl n) → n ∈ m.prep)
    (hl : z.1.tables.lookup I = none) {x : Move G} (hx : ¬ m.Holds x) :
    ∀ r ∈ (step Task.plan (realMode G g) x z).support, r.2.1.tables.lookup I = none := by
  have hK := keeps G Task.plan hG hρ
  intro r hr
  rcases Stop.moves_tables (hK.2.2 _ _ x z r hr) with h | ⟨c, r', p, a, kk, I', T, rfl, hc, hh, hrid, -, htab⟩
  · rw [h]; exact hl
  · have hne : I' ≠ I := by
      rintro rfl
      apply hx
      show c ∈ m.prep
      by_cases h0 : a.transcript.past = []
      · have hn := first_nonce hc h0 hh
        have hf := hz_fine hw hc
        refine hJ a.party c ?_
        have hseat : a.party ∈ a.transcript.task.parties ∪ a.transcript.task.receivers := (Finset.mem_sdiff.1 hf.task.2).1
        simp only [Transcript.sid, h0, List.getLast?_singleton, Option.map_some, Option.some.injEq] at hrid
        rw [← hrid]
        simp [hseat, hn]
      · exact hJ a.party c (rid_nonce hw hc h0 hrid)
    rw [htab]
    have hb : (I == I') = false := beq_false_of_ne fun e => hne e.symm
    simp only [List.lookup, hb]
    exact hl

end MoulinMajority.Find
