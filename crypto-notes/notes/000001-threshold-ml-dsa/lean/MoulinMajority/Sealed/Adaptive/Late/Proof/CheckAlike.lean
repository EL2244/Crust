import MoulinMajority.Sealed.Adaptive.Late.Proof.Sane
/-! # Two worlds that differ in late names, and in streams that no later step reads -/
open MoulinMajority.Check MoulinMajority.Adaptive.Packed
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Late
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {ρ : Task G → Plan} {w w' : World G} {I : SessionId G} {v c : ℕ} {a b : PrepRun G}

/-- The runs of w' are those of w but for late names, and a run that takes no late name holds the same in both. -/
structure Alike (w w' : World G) : Prop where
  runs : List.Forall₂ Renames w.runs w'.runs
  tags : w'.tags = w.tags
  keys : w'.tables.map (·.1) = w.tables.map (·.1)
  committed : w'.committed = w.committed
  own : ∀ a ∈ w.runs, a.transcript.past ≠ [] → a.transcript.past.length ≠ 1 ∨ a.transcript.task matches .batch .. → w'.own a = w.own a
namespace Alike
variable (h : Alike w w')
include h
theorem length : w'.runs.length = w.runs.length := h.runs.length_eq.symm
theorem back (hb : w'.runs[c]? = some b) : ∃ a, w.runs[c]? = some a ∧ Renames a b := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  have lt' : c < w.runs.length := h.length ▸ lt
  exact ⟨_, List.getElem?_eq_getElem lt', (List.forall₂_iff_get.1 h.runs).2 c lt' lt⟩
theorem on (ha : w.runs[c]? = some a) : ∃ b, w'.runs[c]? = some b ∧ Renames a b := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  have lt' : c < w'.runs.length := h.length.symm ▸ lt
  exact ⟨_, List.getElem?_eq_getElem lt', (List.forall₂_iff_get.1 h.runs).2 c lt lt'⟩
theorem mem (ha : a ∈ w.runs) : ∃ b ∈ w'.runs, Renames a b :=
  let ⟨_, e⟩ := List.mem_iff_getElem?.1 ha; let ⟨b, e', r⟩ := h.on e; ⟨b, List.mem_of_getElem? e', r⟩
theorem mem_back (hb : b ∈ w'.runs) : ∃ a ∈ w.runs, Renames a b :=
  let ⟨_, e⟩ := List.mem_iff_getElem?.1 hb; let ⟨a, e', r⟩ := h.back e; ⟨a, List.mem_of_getElem? e', r⟩
theorem index (d : Transcript G) : w'.index d = w.index d := by simp only [World.index, List.map_reverse, h.keys]
theorem peer (d : Transcript G) (j : Party G) : Option.Rel Renames (w.peerRun d j) (w'.peerRun d j) :=
  find_renames h.runs _ fun a b r => by rw [r.party, r.transcript]
theorem countP (p : PrepRun G → Bool) (hp : ∀ a b, Renames a b → p b = p a) : w'.runs.countP p = w.runs.countP p := by
  have k := h.runs
  generalize w'.runs = l' at k
  generalize w.runs = l at k
  induction k with
  | nil => rfl
  | cons r _ ih => rw [List.countP_cons, List.countP_cons, ih, hp _ _ r]
theorem differ (r : Renames a b) (ha : a.party ∉ G.corrupt) {j : Party G} (hj : j ∉ G.corrupt) : w'.KeysDiffer b j ↔ w.KeysDiffer a j := by
  unfold World.KeysDiffer
  rw [r.honest j hj, r.transcript, r.party]
  refine or_congr_right ?_
  have := h.peer a.transcript j
  generalize w.peerRun a.transcript j = u at this
  generalize w'.peerRun a.transcript j = u' at this
  cases this with
  | none => simp
  | some r' => simp [r'.honest _ ha]
theorem fine (f : w.Fine ρ c a) (r : Renames a b) (hb : w'.runs[c]? = some b)
    (u : ∀ n a', w.runs[n]? = some a' → a'.party = a.party → a'.transcript.sid = a.transcript.sid → a.transcript.past ≠ [] → n = c) :
    w'.Fine ρ c b := by
  have hc : a.party ∉ G.corrupt := (mem_sdiff.1 f.task.2).2
  have st : steps ρ b = steps ρ a := by simp only [steps, r.party, r.transcript]
  have at' (n : ℕ) (y) (h : b.log.reverse[n]? = some y) : ∃ y', a.log.reverse[n]? = some y' ∧ y'.1 = y.1 ∧ y'.2.entry = y.2.entry := by
    have e1 := congrArg (·.reverse[n]?) r.steps; have e2 := congrArg (·.reverse[n]?) r.entries
    simp only [← List.map_reverse, List.getElem?_map, h, Option.map_some] at e1 e2
    rcases e : a.log.reverse[n]? with _ | y'
    · simp [e] at e1
    · rw [e] at e1 e2; exact ⟨y', rfl, (Option.some.inj e1).symm, (Option.some.inj e2).symm⟩
  refine ⟨by rw [r.transcript, r.party]; exact f.task, by rw [r.transcript, r.party, h.length]; exact f.nonce, fun hp => ?_, ?_,
    by rw [r.wait, st, r.transcript]; exact f.wait, by rw [r.result, st, r.transcript]; exact f.kept, ?_, fun n q y hq hy => ?_, ?_⟩
  · rw [r.transcript] at hp
    rw [r.transcript, r.party, h.index]
    refine ⟨?_, (f.mate hp).2⟩
    have := h.peer a.transcript a.party
    rw [(f.mate hp).1] at this
    rcases e : w'.peerRun a.transcript a.party with _ | b'
    · rw [e] at this; cases this
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some e)
    obtain ⟨a', ha', r'⟩ := h.back hn
    have p := List.find?_some e
    simp only [decide_eq_true_eq, r'.party, r'.transcript] at p
    cases u n a' ha' p.1 p.2.2 hp
    rw [hb] at hn; exact hn.symm
  · rw [List.map_reverse, r.steps, ← List.map_reverse, st, r.transcript]; exact f.sent
  · have := congrArg List.length r.steps
    simp only [List.length_map] at this
    rw [r.transcript, this]; exact f.length
  · obtain ⟨y', hy', e1, e2⟩ := at' n y hy
    have := f.tested n q y' (r.transcript ▸ hq) hy'
    rw [r.party, r.transcript, h.tags, ← e1, ← e2]
    exact ⟨this.1, fun j hj => ⟨fun hn k => (this.2 j hj).1 hn ((h.differ r hc (mem_sdiff.1 hj).2).1 k), (this.2 j hj).2⟩⟩
  · rw [r.transcript, r.party, r.received, r.dither]
    refine ⟨fun h => ?_, f.early.2.1, f.early.2.2.1, fun j hj h => f.early.2.2.2 j hj (r.honest j hj ▸ h)⟩
    rw [r.eq_of (.inl (by omega))]; exact f.early.1 h
theorem tidy (hw : w.Tidy ρ) : w'.Tidy ρ := by
  refine ⟨fun c b hb => ?_, ?_, by rw [h.keys]; exact hw.tables, fun τ => ?_, ?_⟩
  · obtain ⟨a, ha, r⟩ := h.back hb
    refine h.fine (hw.runs c a ha) r hb fun n a' ha' e1 e2 hp => ?_
    obtain ⟨q, hq⟩ := List.getLast?_isSome.2 hp |> Option.isSome_iff_exists.1
    have hp' : a'.transcript.past ≠ [] := Transcript.rid_isSome.1 (e2 ▸ Transcript.rid_isSome.2 hp)
    obtain ⟨q', hq'⟩ := List.getLast?_isSome.2 hp' |> Option.isSome_iff_exists.1
    have n1 := ((hw.runs c a ha).nonce q hq).1; have n2 := ((hw.runs n a' ha').nonce q' hq').1
    simp only [Transcript.sid, hq, hq', Option.map_some, Option.some.injEq, Prod.mk.injEq] at e2
    have m := (mem_sdiff.1 (hw.runs c a ha).task.2).1
    have := congrFun e2.2.1 a.party
    rw [e2.1, if_pos m, if_pos m, n1, ← e1, n2] at this
    exact Sum.inl.inj (Option.some.inj this)
  · have len : w'.tables.length = w.tables.length := by simpa using congrArg List.length h.keys
    rw [h.length, len, h.countP _ fun a b r => by rw [r.transcript]]
    exact ⟨hw.count.1, hw.count.2.1, fun t => (h.countP _ fun a b r => by rw [r.transcript, r.party]).trans_le (hw.count.2.2 t)⟩
  · have one {a b : PrepRun G} (r : Renames a b) : (∃ n y, b.log.reverse[n]? = some y ∧ b.party ∈ y.1.echo ∧ τ = (b.party, b.transcript.upto n, y.2.entry)) ↔
        ∃ n y, a.log.reverse[n]? = some y ∧ a.party ∈ y.1.echo ∧ τ = (a.party, a.transcript.upto n, y.2.entry) := by
      refine exists_congr fun n => ?_
      have e1 := congrArg (·.reverse[n]?) r.steps; have e2 := congrArg (·.reverse[n]?) r.entries
      simp only [← List.map_reverse, List.getElem?_map] at e1 e2
      rw [r.party, r.transcript]
      rcases e : a.log.reverse[n]? with _ | y <;> rcases e' : b.log.reverse[n]? with _ | y' <;> rw [e, e'] at e1 e2 <;> simp at e1 e2 ⊢
      rw [e1, e2]
    rw [h.tags, hw.tags]
    exact ⟨fun ⟨a, m, k⟩ => let ⟨b, m', r⟩ := h.mem m; ⟨b, m', (one r).2 k⟩, fun ⟨b, m, k⟩ => let ⟨a, m', r⟩ := h.mem_back m; ⟨a, m', (one r).1 k⟩⟩
  · rw [h.committed]
    refine ⟨hw.passed.1, fun I => (hw.passed.2 I).trans ⟨fun ⟨a, m, k⟩ => ?_, fun ⟨b, m, k⟩ => ?_⟩⟩
    · obtain ⟨b, m', r⟩ := h.mem m; exact ⟨b, m', by rwa [r.transcript, r.result]⟩
    · obtain ⟨a, m', r⟩ := h.mem_back m; exact ⟨a, m', by rwa [r.transcript, r.result] at k⟩
theorem lister (l : w'.Lister ρ I v b) : ∃ a, w.Lister ρ I v a := by
  obtain ⟨hn, hb, hr, hd, hc, hy⟩ := l
  obtain ⟨a, ha, r⟩ := h.mem_back hb
  rw [r.transcript] at hr; rw [r.party] at hd hc
  rw [show Stop.heard ρ b = Stop.heard ρ a by simp only [Stop.heard, r.transcript]] at hy
  exact ⟨a, hn, ha, hr, hd, hc, hy⟩
theorem dead (k : w.DeadAt I) : w'.DeadAt I := by
  obtain ⟨a, ha, hr, hd⟩ := k
  obtain ⟨b, hb, r⟩ := h.mem ha
  have lock (l : b.Locked) : a.Locked := by
    obtain ⟨y, m, e⟩ := l
    have : y.1 ∈ a.log.map (·.1) := r.steps ▸ List.mem_map.2 ⟨y, m, rfl⟩
    obtain ⟨y', m', e'⟩ := List.mem_map.1 this
    exact ⟨y', m', by rw [e']; exact e⟩
  refine ⟨b, hb, by rw [r.transcript]; exact hr, hd.imp (fun k => ⟨by rw [r.wait]; exact k.1, fun l => k.2 (lock l)⟩) fun ⟨k, j, hj, ne, nm⟩ => ?_⟩
  rw [r.transcript, r.party]
  exact ⟨k, j, hj, ne, by rw [r.honest j (mem_sdiff.1 hj).2]; exact nm⟩
theorem holds {d : Transcript G} {j : Party G}
    (k : ∀ m ∈ w.peerRun d j, m.transcript.past.length ≠ 1 ∨ m.transcript.task matches .batch ..) : w'.holds d j = w.holds d j := by
  have := h.peer d j
  unfold World.holds
  rcases e : w.peerRun d j with _ | m <;> rw [e] at this
  · generalize w'.peerRun d j = u' at this
    cases this; rfl
  · generalize w'.peerRun d j = u' at this
    cases this with
    | some r =>
      rw [r.eq_of ((k m e).imp_right .inr)]
      exact h.own m (mate_spec e).1 (Transcript.rid_isSome.1 (mate_spec e).2.2.1) (k m e)
theorem safe (hG : G.Ok) (hρ : Fitting ρ) (hw : w.Sane ρ) (k : w.Safe ρ I v) : w'.Safe ρ I v := by
  refine k.imp h.dead fun ⟨a, hL, hb⟩ => ?_
  have hmates := Stop.mates_of_lister hG hρ hw hL
  obtain ⟨hn, ha, hr, hd, hc, y, hy, hpl⟩ := hL
  have ht : I.1 = a.transcript.task := Stop.task_of_rid hr
  have h3 := Stop.three_of_heard hy
  obtain ⟨b, mb, r⟩ := h.mem ha
  obtain rfl : b = a := r.eq_of (.inl (by omega))
  refine ⟨b, ⟨hn, mb, hr, hd, hc, y, hy, hpl⟩, fun ⟨y', hy', e⟩ => hb ⟨y', hy', ?_⟩⟩
  by_cases hk : b.transcript.task.slots = 0
  · have hn' : b.transcript.task.receivers = ∅ := ht ▸ hn
    have hsp : Stop.SamePoints ρ w w' b.transcript b.transcript := ⟨rfl, fun bb j hj => by
      obtain ⟨m, hm, h2, -⟩ := hmates j (ht ▸ hj)
      simp only [World.points]
      rw [h.holds fun m' hm' => by cases hm.symm.trans hm'; exact .inl (by omega)]⟩
    rw [if_neg (not_not.2 hk)] at e ⊢
    rwa [Stop.coinP_same hn' hsp, Stop.badP_same hn' hsp, Stop.coinQ_same hn' hsp, Stop.badQ_same hn' hsp] at e
  · have : w'.holds b.transcript = w.holds b.transcript := funext fun j => h.holds fun m hm => .inr (by
      rw [mate_task hm]; revert hk; cases b.transcript.task <;> simp [Task.slots])
    rw [if_pos hk] at e ⊢
    rwa [show w'.pointsK b.transcript = w.pointsK b.transcript from funext₂ fun _ _ => by rw [World.pointsK, World.pointsK, this]] at e
end Alike
end MoulinMajority.Adaptive.Late
