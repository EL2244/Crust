-- Counterpart under static corruption: `MoulinMajority.Proof.Invariants.Mate`.
import MoulinMajority.Adaptive.Static.Proof.FlowBase
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games
variable {G : Setup} {ρ : Task G → Plan} {w : World G} {a b : PrepRun G} {d d' : Transcript G} {j : Party G}

theorem Transcript.rid_isSome : d.sid.isSome ↔ d.past ≠ [] := by
  simp [Transcript.sid]
theorem Transcript.t_of_rid (h : d.sid.isSome) (e : d.sid = d'.sid) : d.task = d'.task := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (by simpa [Transcript.sid] using h : d.past.getLast?.isSome)
  have h' : d'.sid.isSome := e ▸ h
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 (by simpa [Transcript.sid] using h' : d'.past.getLast?.isSome)
  simp only [Transcript.sid, hr, hr', Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
  exact e.1
theorem Transcript.nonce_of_rid {r r' : Broadcast G} (hr : d.past.getLast? = some r) (hr' : d'.past.getLast? = some r')
    (e : d.sid = d'.sid) (hj : j ∈ d.task.parties ∪ d.task.receivers) : r.nonces j = r'.nonces j := by
  simp only [Transcript.sid, hr, hr', Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨e1, e2, -⟩ := e
  have := congrFun e2 j
  rw [if_pos hj, if_pos (e1 ▸ hj)] at this
  exact Option.some.inj this

def World.Named (w : World G) : Prop :=
  ∀ (c : ℕ) (a : PrepRun G), w.runs[c]? = some a → a.party ∈ a.transcript.task.parties ∪ a.transcript.task.receivers ∧ ∀ r ∈ a.transcript.past.getLast?, r.nonces a.party = .inl c
theorem World.Tidy.named (hw : w.Tidy ρ) : w.Named := fun c a hc =>
  ⟨(Finset.mem_sdiff.1 (hw.runs c a hc).task.2).1, fun r hr => ((hw.runs c a hc).nonce r hr).1⟩
theorem named_unique (hN : w.Named) (ha : a ∈ w.runs) (hb : b ∈ w.runs) (hs : a.party = b.party) (hr : a.transcript.sid.isSome)
    (e : a.transcript.sid = b.transcript.sid) : a = b := by
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.1 hb
  have hr' : b.transcript.sid.isSome := e ▸ hr
  obtain ⟨r, er⟩ := Option.isSome_iff_exists.1 (by simpa [Transcript.sid] using hr : a.transcript.past.getLast?.isSome)
  obtain ⟨r', er'⟩ := Option.isSome_iff_exists.1 (by simpa [Transcript.sid] using hr' : b.transcript.past.getLast?.isSome)
  have n1 := (hN c a hc).2 r (by simp [er])
  have n2 := (hN c' b hc').2 r' (by simp [er'])
  have := Transcript.nonce_of_rid er er' e (hN c a hc).1
  rw [← hs] at n2
  rw [n1, n2] at this
  cases this
  exact Option.some.inj (hc.symm.trans hc')
theorem mate_iff (hN : w.Named) : w.peerRun d j = some b ↔ b ∈ w.runs ∧ b.party = j ∧ b.transcript.sid.isSome ∧ b.transcript.sid = d.sid := by
  constructor
  · intro h
    have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    exact ⟨List.mem_of_find?_eq_some h, this⟩
  · rintro ⟨hb, hs, hr, e⟩
    rcases h : w.peerRun d j with _ | x
    · have := List.find?_eq_none.1 h b hb
      simp [hs, e] at this
      rw [e, this] at hr; simp at hr
    · have := List.find?_some h
      simp only [decide_eq_true_eq] at this
      rw [named_unique hN (List.mem_of_find?_eq_some h) hb (this.1.trans hs.symm) this.2.1 (this.2.2.trans e.symm)]
theorem mate_none (hN : w.Named) : w.peerRun d j = none ↔ ∀ b ∈ w.runs, b.party = j → b.transcript.sid.isSome → b.transcript.sid ≠ d.sid := by
  constructor
  · intro h b hb hs hr e; have := (mate_iff hN).2 ⟨hb, hs, hr, e⟩; rw [h] at this; cases this
  · intro h; rcases e : w.peerRun d j with _ | x
    · rfl
    · obtain ⟨hx, hs, hr, he⟩ := (mate_iff hN).1 e; exact absurd he (h x hx hs hr)

theorem mate_spec (h : w.peerRun d j = some b) : b ∈ w.runs ∧ b.party = j ∧ b.transcript.sid.isSome ∧ b.transcript.sid = d.sid := by
  have := List.find?_some h
  simp only [decide_eq_true_eq] at this
  exact ⟨List.mem_of_find?_eq_some h, this⟩
theorem mate_unique (hw : w.Tidy ρ) (ha : a ∈ w.runs) (hb : b ∈ w.runs) (hs : a.party = b.party) (hr : a.transcript.sid.isSome)
    (e : a.transcript.sid = b.transcript.sid) : a = b := by
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.1 hb
  have fa := hw.runs c a hc; have fb := hw.runs c' b hc'
  have hr' : b.transcript.sid.isSome := e ▸ hr
  obtain ⟨r, er⟩ := Option.isSome_iff_exists.1 (by simpa [Transcript.sid] using hr : a.transcript.past.getLast?.isSome)
  obtain ⟨r', er'⟩ := Option.isSome_iff_exists.1 (by simpa [Transcript.sid] using hr' : b.transcript.past.getLast?.isSome)
  have n1 := (fa.nonce r (by simp [er])).1
  have n2 := (fb.nonce r' (by simp [er'])).1
  have := Transcript.nonce_of_rid er er' e (fa.task.2 |> Finset.mem_sdiff.1 |>.1)
  rw [← hs] at n2
  rw [n1, n2] at this
  cases this
  exact Option.some.inj (hc.symm.trans hc')
theorem mate_eq (hw : w.Tidy ρ) (hb : b ∈ w.runs) (hs : b.party = j) (hr : b.transcript.sid.isSome) (e : b.transcript.sid = d.sid) :
    w.peerRun d j = some b := by
  rcases h : w.peerRun d j with _ | x
  · have := List.find?_eq_none.1 h b hb
    simp [hs, e] at this
    rw [e, this] at hr; simp at hr
  · obtain ⟨hx, hxs, hxr, hxe⟩ := mate_spec h
    rw [mate_unique hw hx hb (hxs.trans hs.symm) hxr (hxe.trans e.symm)]
theorem mate_task (h : w.peerRun d j = some b) : b.transcript.task = d.task := by
  obtain ⟨-, -, hr, e⟩ := mate_spec h
  exact Transcript.t_of_rid hr e
end MoulinMajority.Adaptive
