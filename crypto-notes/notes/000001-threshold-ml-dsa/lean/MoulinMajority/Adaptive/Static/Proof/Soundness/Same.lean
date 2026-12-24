-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.Same`.
import MoulinMajority.Adaptive.Static.Proof.Packed.StopRun
import MoulinMajority.Adaptive.Static.Proof.Soundness.Plan
import MoulinMajority.Adaptive.Static.Proof.Soundness.SameBase
open MoulinMajority.Adaptive.Packed
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Stop
open Classical Finset
open scoped ENNReal
variable {G : Setup} {U : Above G}

theorem lookup_isSome_of_mem {β γ : Type} [BEq β] [LawfulBEq β] (a : β) :
    ∀ l : List (β × γ), a ∈ l.map (·.1) → (l.lookup a).isSome
  | [], h => by simp at h
  | (x, y) :: l, h => by
    simp only [List.lookup_cons]
    split
    · rfl
    · rename_i hx
      simp only [List.map_cons, List.mem_cons] at h
      rcases h with e | h
      · subst e; simp at hx
      · exact lookup_isSome_of_mem a l h
theorem lookup_isSome_of_index {w : World G} {d : Transcript G} {I : SessionId G} (hI : d.sid = some I)
    (h : (w.index d).isSome) : (w.tables.lookup I).isSome := by
  simp only [World.index, hI, Option.bind_some, Option.isSome_iff_exists] at h
  obtain ⟨n, hn⟩ := h
  have hm : I ∈ w.tables.reverse.map (·.1) := by
    by_contra hm
    rw [← List.idxOf?_eq_none_iff] at hm
    rw [hm] at hn
    simp at hn
  exact lookup_isSome_of_mem I w.tables (by simpa using hm)
theorem rid_cons (d : Transcript G) (r : Broadcast G) (h : d.past ≠ []) : (⟨d.task, r :: d.past⟩ : Transcript G).sid = d.sid := by
  rcases d with ⟨t, _ | ⟨x, xs⟩⟩
  · exact absurd rfl h
  · simp [Transcript.sid, List.getLast?_cons_cons]

variable (ρ : Task G → Plan)

theorem not_done_early {w : World G} (hw : w.Sane ρ) {c : ℕ} {a : PrepRun G} (h1 : w.runs[c]? = some a)
    {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} (hk : a.wait = some k) (hn : a.transcript.past.length < 2)
    (r : Broadcast G) (l : Party G → Vals) (κ : PrepResult G) : k r l ≠ .done κ := by
  obtain ⟨s, hs⟩ := (hw.runs c a h1).wait k hk
  obtain ⟨k₀, e0, h0⟩ := member_shape (ρ a.transcript.task) a.transcript.task a.party
  simp only [steps, e0] at hs
  have hg : a.transcript.gots.length = a.transcript.past.length := by simp [Transcript.gots]
  rcases hq : a.transcript.gots with _ | ⟨g, _ | ⟨g', γ⟩⟩
  · rw [hq] at hs
    simp only [PartySteps.after, PartySteps.send.injEq] at hs
    obtain ⟨-, rfl⟩ := hs
    obtain ⟨s1, k1, e1, -⟩ := h0 r l
    rw [e1]; simp
  · rw [hq] at hs
    obtain ⟨s1, k1, e1, h1'⟩ := h0 g.1 g.2
    simp only [PartySteps.after, e1, PartySteps.send.injEq] at hs
    obtain ⟨-, rfl⟩ := hs
    obtain ⟨s2, k2, e2⟩ := h1' r l
    rw [e2]; simp
  · rw [hq] at hg; simp at hg; omega
theorem answer_reply (st : Stages) (hG : G.Ok) (aim : Aim G) (c : ℕ) (r : Broadcast G) (p : Private G) (w : World G) (hw : w.Sane ρ)
    (hL : ¬ Stop.Lose ρ w) :
    answer ρ (mode' ρ U true aim 0) (.reply c r p) w = answer ρ (mode' ρ U false aim 0) (.reply c r p) w := by
  simp only [answer]
  rcases h1 : w.runs[c]? with _ | a
  · rfl
  dsimp only
  rcases h2 : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with _ | x | F
  · rfl
  · dsimp only; split_ifs <;> dsimp only
  dsimp only
  by_cases h3 : a.transcript.past.length = 0 ∧ ¬(r.nonces a.party = Sum.inl c ∧ ∀ (j : Party G) (i : ℕ), r.nonces j = Sum.inl i → i < w.runs.length)
  · simp only [if_pos h3]
  simp only [if_neg h3]
  obtain ⟨k, l, hk, rfl⟩ := take_inr h2
  by_cases hF : ∃ κ, k r l = .done κ
  · obtain ⟨κ, hκ⟩ := hF
    have hn : 2 ≤ a.transcript.past.length := by
      by_contra h
      exact not_done_early ρ hw h1 hk (by omega) r l κ hκ
    have hne : a.transcript.past ≠ [] := by intro e; rw [e] at hn; simp at hn
    obtain ⟨-, hix⟩ := (hw.runs c a h1).mate hne
    have hrid := rid_cons a.transcript r hne
    obtain ⟨I, hI⟩ : ∃ I, a.transcript.sid = some I := by
      rcases e : a.transcript.sid with _ | I
      · simp [World.index, e] at hix
      · exact ⟨I, rfl⟩
    have hlk := lookup_isSome_of_index hI hix
    have h0 : a.transcript.past.length ≠ 0 := by omega
    have h01 : a.transcript.past.length ≠ 1 := by omega
    have h1' : ¬ (a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0) := fun e => h01 e.1
    have hh : a.transcript.task.receives a.transcript.past.length a.own.1.received p.received = a.own.1.received := by
      by_cases hpk : a.transcript.task.slots = 0
      · rw [Task.hands_plain hpk, if_neg h01]
      · exact Halt.hands_late hpk (by have := (Halt.take_done st hG hw.toTidy h1 hpk (hκ ▸ h2)).1; omega) _ _
    rw [hκ]
    simp only [hrid, hI, hlk, if_true, if_neg h1', if_neg h0, hh, pure_bind]
    apply settle_done_first
    intro I' hI' hnone
    refine (sound_set ρ w c a _ h1 ?_ ?_ ?_ ?_ ?_ _).2 ?_
    · rfl
    · simpa using hrid
    · rfl
    · rfl
    · rfl
    by_contra hs
    refine hL ⟨c, a, k, r, l, κ, h1, hk, hκ, ⟨p, h2⟩, hn, fun I'' hI'' => ?_, hs⟩
    have : I'' = I' := by
      have e1 : a.transcript.sid = some I'' := hI''
      have e2 : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I' := hI'
      rw [hrid, e1] at e2
      exact Option.some.inj e2
    rw [this]; exact hnone
  · push Not at hF
    have e := fun w' a' => settle_fly_first (U := U) ρ aim w' c a' (k r l) hF
    have et : (mode' ρ U true aim 0).table = (mode' ρ U false aim 0).table := rfl
    have ed : (mode' ρ U true aim 0).dither = (mode' ρ U false aim 0).dither := rfl
    simp only [e, et, ed]
theorem answer_first (st : Stages) (hG : G.Ok) (aim : Aim G) (x : Move G) (w : World G) (hw : w.Sane ρ) (hL : ¬ Stop.Lose ρ w) :
    answer ρ (mode' ρ U true aim 0) x w = answer ρ (mode' ρ U false aim 0) x w := by
  cases x with
  | reply c r p => exact answer_reply ρ st hG aim c r p w hw hL
  | start j t =>
    simp only [answer]
    obtain ⟨k₀, e0, -⟩ := member_shape (ρ t) t j
    simp only [e0]
    have e := fun (w' : World G) a' => settle_fly_first (U := U) ρ aim w' w.runs.length a' (.send {} k₀) (by intro κ h; cases h)
    have ek : (mode' ρ U true aim 0).takes = (mode' ρ U false aim 0).takes := rfl
    simp only [e, ek]
  | abort c => rfl
  | look => rfl
  | online x => rfl
theorem same (st : Stages) : Same := by
  intro G ρ U aim x z hG _ hz hL
  simp only [step, answer_first ρ st hG aim x z.1 hz hL]
end MoulinMajority.Adaptive.Stop
