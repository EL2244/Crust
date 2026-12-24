import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Invariants.Mate
noncomputable section
namespace MoulinMajority.Key.SW
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {O Q β : Type} {R : Q → Type}

theorem Flow.sent_length_done {p : PartySteps G O Q R β} {l : List (Got G)} {b : β} (h : p.after l = .done b) :
    (p.sent l).length ≤ l.length := by
  induction l generalizing p with
  | nil => cases p <;> simp_all [PartySteps.sent, PartySteps.after]
  | cons x l ih => cases p <;> simp_all [PartySteps.sent, PartySteps.after]
theorem Flow.fly_of_sent {p : PartySteps G O Q R β} {l : List (Got G)} {x : Got G} (h : (p.sent (l ++ [x])).length = l.length + 1) :
    ∃ s k, p.after l = .send s k := by
  induction l generalizing p with
  | nil => cases p <;> simp_all [PartySteps.sent, PartySteps.after]
  | cons y l ih => cases p <;> simp_all [PartySteps.sent, PartySteps.after]
theorem Digest.gots_last {d : Transcript G} {n : ℕ} (h : d.past.length = n + 1) :
    ∃ r, d.gots = (d.upto n).gots ++ [(r, r.list)] := by
  obtain ⟨t, past⟩ := d
  cases past with
  | nil => simp at h
  | cons r rest =>
    refine ⟨r, ?_⟩
    simp only [List.length_cons, add_left_inj] at h
    simp [Transcript.gots, Transcript.upto, h]

theorem kept_same (passed : AllCommitted) (planned : Planned) (ok : G.Ok) {w : World G} (hw : w.Sane Task.plan)
    {a b : PrepRun G} (ha : a ∈ w.runs) (hb : b ∈ w.runs) (hr : a.transcript.sid = b.transcript.sid) (hs : a.transcript.sid.isSome)
    {κa κb : PrepResult G} (hka : a.result = some κa) (hkb : b.result = some κb) : κa = κb := by
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  have fa := hw.runs c a hc
  have hta : a.transcript.task = b.transcript.task := Transcript.t_of_rid hs hr
  have hj : a.party ∈ (b.transcript.task.parties ∪ b.transcript.task.receivers) \ G.corrupt := hta ▸ fa.task.2
  obtain ⟨a', ha', -, hlen, hup, hcont⟩ := passed G Task.plan w ok (planned G ok) hw b hb κb hkb a.party hj
  obtain ⟨ha'r, ha's, ha'i, ha'd⟩ := mate_spec ha'
  have e : a' = a := mate_unique hw.toTidy ha'r ha ha's ha'i (ha'd.trans hr.symm)
  subst e
  have sent := congrArg List.length fa.sent
  have kept := (fa.kept κa).1 hka
  rw [List.length_map, List.length_reverse, hlen] at sent
  have m_le := Flow.sent_length_done kept
  have hm : a'.transcript.past.length = b.transcript.past.length := by
    have := fa.length
    have hg : a'.transcript.gots.length = a'.transcript.past.length := by simp [Transcript.gots]
    omega
  obtain ⟨s0, k0, h0⟩ : ∃ s k, steps Task.plan a' = .send s k := ⟨_, _, rfl⟩
  cases hn : b.transcript.past.length with
  | zero =>
    rw [hn] at hm
    have : a'.transcript.gots = [] := by simp [Transcript.gots, List.length_eq_zero_iff.1 hm]
    rw [this, h0] at kept
    cases kept
  | succ n' =>
    rw [hn] at hm hcont sent
    simp only [Nat.add_sub_cancel] at hcont
    obtain ⟨r, hr⟩ := Digest.gots_last hm
    have hl : (a'.transcript.upto n').gots.length = n' := by
      simp [Transcript.gots, Transcript.upto, hm]
    rw [hr] at sent kept
    obtain ⟨s, k, hf⟩ := Flow.fly_of_sent (sent.symm.trans (by rw [hl]))
    rw [PartySteps.after_append, hf, PartySteps.after_fly_cons, PartySteps.after_nil, hcont r r.list k s hf] at kept
    split at kept <;> cases kept
    rfl
end MoulinMajority.Key.SW
