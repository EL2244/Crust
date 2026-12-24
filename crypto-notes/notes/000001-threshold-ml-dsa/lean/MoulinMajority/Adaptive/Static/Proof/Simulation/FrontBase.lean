-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.FrontBase`.
import MoulinMajority.Adaptive.Static.Proof.Invariants.Defs
import MoulinMajority.Adaptive.Static.Proof.Invariants.Mate
import MoulinMajority.Adaptive.Static.Proof.Invariants.Run
import MoulinMajority.Adaptive.Static.Proof.Simulation.Plan
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {ρ : Task G → Plan} {w w' : World G} {a b : PrepRun G} {c : ℕ} {d : Transcript G} {j : Party G}

theorem upto_length {n : ℕ} (h : n ≤ d.past.length) : (d.upto n).past.length = n := by
  simp only [Transcript.upto, List.length_drop]; omega
theorem le_of_upto {n : ℕ} (h : (d.upto n).past.length = n) : n ≤ d.past.length := by
  simp only [Transcript.upto, List.length_drop] at h; omega
theorem upto_of_suffix {d d' : Transcript G} (ht : d'.task = d.task) (h : d.past <:+ d'.past) {n : ℕ} (hn : n ≤ d.past.length) :
    d'.upto n = d.upto n := by
  obtain ⟨l, e⟩ := h
  simp only [Transcript.upto, ht, ← e, List.length_append, Transcript.mk.injEq, true_and]
  rw [show l.length + d.past.length - n = l.length + (d.past.length - n) by omega, List.drop_length_add_append]
theorem rid_of_suffix {d d' : Transcript G} (ht : d'.task = d.task) (h : d.past <:+ d'.past) (hn : d.past ≠ []) : d'.sid = d.sid := by
  obtain ⟨l, e⟩ := h
  simp only [Transcript.sid, ht, ← e, List.getLast?_append]
  cases h : d.past.getLast? with
  | none => exact (hn (List.getLast?_eq_none_iff.1 h)).elim
  | some x => rfl
theorem rid_upto {n : ℕ} (h1 : 1 ≤ n) (h : n ≤ d.past.length) : (d.upto n).sid = d.sid :=
  (rid_of_suffix (d := d.upto n) (d' := d) rfl (List.drop_suffix _ _) fun e => by
    have := upto_length h; rw [e] at this; simp at this; omega).symm
theorem mate_of_rid {d d' : Transcript G} (h : d.sid = d'.sid) (j : Party G) : w.peerRun d j = w.peerRun d' j := by
  simp only [World.peerRun, h]

theorem front_lock (hG : G.Ok) (hw : w.Tidy ρ) (hc : w.runs[c]? = some a) {m : ℕ} {y} (hm : a.log.reverse[m]? = some y)
    (hs : y.1.step matches .commit) : a.log.length = m + 1 ∧ (if a.transcript.task.slots = 0 then 2 else 10) ≤ m ∧ m ≤ a.transcript.past.length ∧
      (a.transcript.task.slots = 0 → ∃ echo κ, (ρ a.transcript.task).stage a.transcript.task (a.transcript.upto m).gots = some (.inl (.lock echo κ)) ∧ y.1.echo = echo) := by
  have hn := (log_flight hw hc hm).1
  refine ⟨lock_last hw hc hm hs, ?_, hn, fun h0 => ?_⟩
  · split
    · obtain ⟨σ, h1, e⟩ := fine_stage hw hc ‹_› hm
      obtain ⟨echo, κ, rfl⟩ := Plan.sentAt_lock (e ▸ hs)
      have hl : (a.transcript.upto m).gots.length = m := by rw [Transcript.length_gots, upto_length hn]
      rcases hg : (a.transcript.upto m).gots with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rw [hg] at h1 hl
      · cases h1
      · cases h1
      · simp at hl; omega
    · rw [(fine_sent hG hw hc ‹_› hm).2.2, Packed.sentAt_step] at hs
      by_contra lt
      rw [if_neg (by omega)] at hs
      cases hs
  · obtain ⟨σ, h1, e⟩ := fine_stage hw hc h0 hm
    obtain ⟨echo, κ, rfl⟩ := Plan.sentAt_lock (e ▸ hs)
    exact ⟨echo, κ, h1, by rw [e]; rfl⟩
theorem locked_two (hG : G.Ok) (hw : w.Tidy ρ) (hc : w.runs[c]? = some a) (hl : a.Locked) :
    (if a.transcript.task.slots = 0 then 2 else 10) ≤ a.transcript.past.length := by
  obtain ⟨y, hy, hs⟩ := hl
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.2 hy)
  have := front_lock hG hw hc hm hs
  exact this.2.1.trans this.2.2.1
theorem kept_wait (hw : w.Tidy ρ) (hc : w.runs[c]? = some a) (h : a.result.isSome) : a.wait = none := by
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 h
  rcases e : a.wait with _ | k
  · rfl
  · obtain ⟨s, hs⟩ := (hw.runs c a hc).wait k e
    rw [((hw.runs c a hc).kept κ).1 hκ] at hs
    cases hs

def Older (a b : PrepRun G) : Prop := b.party = a.party ∧ b.transcript.task = a.transcript.task ∧ a.transcript.past <:+ b.transcript.past ∧ a.log <:+ b.log ∧
  (a.transcript.past ≠ [] → b.own.1.named = a.own.1.named) ∧
  (2 ≤ a.transcript.past.length → (a.transcript.task.slots = 0 → b.own.1.received = a.own.1.received) ∧ b.own.2 = a.own.2) ∧
  (a.result.isSome → b.result = a.result) ∧ (a.wait = none → b = a)
theorem mate_grows (hw' : w'.Tidy ρ) (g : w.Grows w') (h : w.peerRun d j = some a) :
    ∃ b, w'.peerRun d j = some b ∧ Older a b ∧ b.transcript.sid = a.transcript.sid ∧
      ((if a.transcript.task.slots = 0 then 2 else 10) ≤ a.transcript.past.length → b.own.1.received = a.own.1.received) := by
  obtain ⟨ha, hs, hr, e⟩ := mate_spec h
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨b, hb, o⟩ := g.runs c a hc
  have er := rid_of_suffix o.2.1 o.2.2.1 (Transcript.rid_isSome.1 hr)
  exact ⟨b, mate_eq hw' (List.mem_of_getElem? hb) (o.1.trans hs) (er ▸ hr) (er.trans e), o, er, g.handed hc hb⟩
theorem lookup_suffix {α β : Type} [BEq α] [LawfulBEq α] {l l' : List (α × β)} (h : l <:+ l') (hn : (l'.map (·.1)).Nodup) {x : α}
    (hx : x ∈ l.map (·.1)) : l'.lookup x = l.lookup x := by
  obtain ⟨m, rfl⟩ := h
  induction m with
  | nil => rfl
  | cons y m ih =>
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at hn
    have : (x == y.1) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl
      exact hn.1 (by rw [List.map_append]; exact List.mem_append_right _ hx)
    rw [List.cons_append, List.lookup, this]
    exact ih hn.2
theorem own_grows (hw : w.Tidy ρ) (hw' : w'.Tidy ρ) (g : w.Grows w') (ha : a ∈ w.runs) (o : Older a b)
    (h2 : 2 ≤ a.transcript.past.length) (hh : b.own.1.received = a.own.1.received) : w'.own b = w.own a := by
  have hne : a.transcript.past ≠ [] := fun e => by rw [e] at h2; simp at h2
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  have hi := ((hw.runs c a hc).mate hne).2
  have er := rid_of_suffix o.2.1 o.2.2.1 hne
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 hne)
  have mem : I ∈ w.tables.map (·.1) := by
    simp only [World.index, hI, Option.bind_some, List.isSome_idxOf?, List.map_reverse, List.mem_reverse] at hi
    exact hi
  simp only [World.own, er, hI, Option.bind_some, lookup_suffix g.tables hw'.tables mem, hh,
    (o.2.2.2.2.2.1 h2).2, o.2.2.2.2.1 hne, o.1]

variable (hw : w.Tidy Task.plan) (hw' : w'.Tidy Task.plan) (g : w.Grows w')
include hw' g
theorem entered_grows (h : w.Entered d j) : w'.Entered d j := by
  obtain ⟨a, ha, hk⟩ := h
  obtain ⟨b, hb, o, -⟩ := mate_grows hw' g ha
  exact ⟨b, hb, by rw [o.2.2.2.2.2.2.1 hk]; exact hk⟩
theorem barred_grows (h : w.Barred d j) : w'.Barred d j := by
  obtain ⟨i, hi, a, ha, hp⟩ := h
  obtain ⟨b, hb, o, er, -⟩ := mate_grows hw' g ha
  refine ⟨i, hi, b, hb, ?_⟩
  rcases hp with hp | ⟨a', ha', hp⟩
  · exact .inl (by rw [o.2.2.2.2.1 (Transcript.rid_isSome.1 (mate_spec ha).2.2.1)]; exact hp)
  · obtain ⟨b', hb', o', -⟩ := mate_grows hw' g ha'
    exact .inr ⟨b', (mate_of_rid er i).trans hb', by
      rw [o'.2.2.2.2.1 (Transcript.rid_isSome.1 (mate_spec ha').2.2.1), o.1]; exact hp⟩
include hw
theorem pays_grows (hG : G.Ok) {D : Due G} (h : w.Pays D) : w'.Pays D := by
  refine ⟨h.ok, h.long, h.told, fun j hj => ?_, h.packed⟩
  obtain ⟨a, ha, hl, hn, hu, κ, h1, h2, h3⟩ := h.seats j hj
  obtain ⟨b, hb, o, -, hh⟩ := mate_grows hw' g ha
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 (mate_spec ha).1
  obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.1 (mate_spec hb).1
  have two := locked_two hG hw hc hl
  obtain ⟨y, hy, hs⟩ := hl
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.2 hy)
  have hm' : b.log.reverse[m]? = some y := by
    obtain ⟨l, e⟩ := o.2.2.2.1
    rw [← e, List.reverse_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hm).1, hm]
  refine ⟨b, hb, ⟨y, o.2.2.2.1.subset hy, hs⟩, ?_, ?_, κ, h1, ?_, ?_⟩
  · rw [lock_last hw' hc' hm' hs, ← lock_last hw hc hm hs, hn]
  · rw [upto_of_suffix o.2.1 o.2.2.1 (le_of_upto (by rw [hu])), hu]
  · rw [own_grows hw hw' g (mate_spec ha).1 o (le_trans (by split <;> omega) two) (hh two)]; exact h2
  · simpa only [steps, o.1, o.2.1] using h3
end MoulinMajority.Adaptive
