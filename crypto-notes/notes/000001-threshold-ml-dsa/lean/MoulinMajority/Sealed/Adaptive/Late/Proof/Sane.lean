import MoulinMajority.Sealed.Adaptive.Late.Proof.SimBase
import MoulinMajority.Adaptive.Proof.Sane
/-! # The late names keep the invariants of the game with falls -/
noncomputable section
namespace MoulinMajority.Adaptive.Late
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {τ : Type} {z : Stand G} {x : Act G}

/-- The static move whose names the act gives. A fall names nothing. -/
def naming : Act G → Move G | .move x => x | .fall _ => .look
theorem late_eq : z.late x = { z with w := @World.late G (Bad.of z.fallen) Task.plan z.w (naming x) } := by cases x <;> rfl
@[simp] theorem late_falls : (z.late x).falls = z.falls := by cases x <;> rfl
@[simp] theorem late_fallen : (z.late x).fallen = z.fallen := by cases x <;> rfl
@[simp] theorem late_s : (z.late x).s = z.s := by cases x <;> rfl
@[simp] theorem late_opened : (z.late x).opened = z.opened := by cases x <;> rfl
theorem late_w : (z.late x).w = @World.late G (Bad.of z.fallen) Task.plan z.w (naming x) := by cases x <;> rfl
@[simp] theorem late_w_tables : (z.late x).w.tables = z.w.tables := by
  let _ := Bad.of z.fallen; rw [late_w, late_tables]
@[simp] theorem late_w_tags : (z.late x).w.tags = z.w.tags := by
  let _ := Bad.of z.fallen; rw [late_w, late_tags]
@[simp] theorem late_w_committed : (z.late x).w.committed = z.w.committed := by
  let _ := Bad.of z.fallen; rw [late_w, late_committed]
@[simp] theorem late_w_length : (z.late x).w.runs.length = z.w.runs.length := by
  let _ := Bad.of z.fallen; rw [late_w, late_length]
theorem late_may {j : Party G} : (z.late x).May j ↔ z.May j := by simp only [Stand.May, late_fallen]
theorem late_spoils {z' : Stand G} : (z.late x).Spoils z' ↔ z.Spoils z' := by simp only [Stand.Spoils, late_w_committed]
theorem late_names (c : ℕ) (p : Private G) : (z.late x).names c p = z.names c p := by
  let _ := Bad.of z.fallen
  simp only [Stand.names, late_fallen]
  refine if_congr ?_ rfl rfl
  rw [late_w, late_get]
  rcases z.w.runs[c]? with _ | a
  · simp
  · simp [(lateRun_renames (ρ := Task.plan) (x := naming x) (a := a) c).transcript]
/-- The flag of a late host is the flag at the renamed state. -/
theorem flagged_late (h : Falling G (Stand G × τ)) (x : Act G) (u : (Stand G × τ) × Bool) :
    flagged (lateOf h) x u = flagged h x ((u.1.1.late x, u.1.2), u.2) := by
  simp only [flagged, lateOf, late_spoils]

section
variable [Bad] {ρ : Task G → Plan} {w : World G} {x : Move G} {a : PrepRun G} {y : Names G}
theorem late_fineF {b : PrepRun G} {c : ℕ} (f : w.FineF ρ c a) (r : Renames a b) (hb : (w.late ρ x).runs[c]? = some b) (idle : a.party ∈ G.corrupt → a.wait = none)
    (u : ∀ n a', w.runs[n]? = some a' → a'.party = a.party → a'.transcript.sid = a.transcript.sid → a.transcript.past ≠ [] → n = c) :
    (w.late ρ x).FineF ρ c b := by
  have st : steps ρ b = steps ρ a := by simp only [steps, r.party, r.transcript]
  have at' (n : ℕ) (y) (h : b.log.reverse[n]? = some y) : ∃ y', a.log.reverse[n]? = some y' ∧ y'.1 = y.1 ∧ y'.2.entry = y.2.entry := by
    have e1 := congrArg (·.reverse[n]?) r.steps; have e2 := congrArg (·.reverse[n]?) r.entries
    simp only [← List.map_reverse, List.getElem?_map, h, Option.map_some] at e1 e2
    rcases e : a.log.reverse[n]? with _ | y'
    · simp [e] at e1
    · rw [e] at e1 e2; exact ⟨y', rfl, (Option.some.inj e1).symm, (Option.some.inj e2).symm⟩
  refine ⟨by rw [r.transcript, r.party]; exact f.task, fun hc => ?_, by rw [r.transcript, r.party, late_length]; exact f.nonce, fun hp => ?_, ?_,
    by rw [r.wait, st, r.transcript]; exact f.wait, by rw [r.result, st, r.transcript]; exact f.kept, ?_, fun n q y hq hy => ?_, ?_⟩
  · rw [r.eq_of (.inr (.inl (idle (r.party ▸ hc))))]
    exact f.gone (r.party ▸ hc)
  · rw [r.transcript] at hp
    rw [r.transcript, r.party, late_index]
    refine ⟨?_, (f.mate hp).2⟩
    have := late_peer (ρ := ρ) (x := x) (w := w) a.transcript a.party
    rw [(f.mate hp).1] at this
    rcases e : (w.late ρ x).peerRun a.transcript a.party with _ | b'
    · rw [e] at this; cases this
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some e)
    obtain ⟨a', ha', r', -⟩ := late_back hn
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
    rw [r.party, r.transcript, late_tags, ← e1, ← e2]
    exact ⟨this.1, fun j hj => ⟨fun hn hc k => (this.2 j hj).1 hn hc ((late_differ r hc (mem_sdiff.1 hj).2).1 k), (this.2 j hj).2⟩⟩
  · rw [r.transcript, r.party, r.received, r.dither]
    refine ⟨fun h => ?_, f.early.2.1, f.early.2.2.1, fun j hj hc h => f.early.2.2.2 j hj hc (r.honest j hj ▸ h)⟩
    rw [r.eq_of (.inl (by omega))]; exact f.early.1 h
theorem late_tidyF (hw : w.TidyF ρ) (idle : w.Idle) : (w.late ρ x).TidyF ρ := by
  refine ⟨fun c b hb => ?_, ?_, by rw [late_tables]; exact hw.tables, fun I hI => ?_, fun τ => ?_, ?_⟩
  · obtain ⟨a, ha, r, -⟩ := late_back hb
    refine late_fineF (hw.runs c a ha) r hb (idle a (List.mem_of_getElem? ha)) fun n a' ha' e1 e2 hp => ?_
    obtain ⟨q, hq⟩ := List.getLast?_isSome.2 hp |> Option.isSome_iff_exists.1
    have hp' : a'.transcript.past ≠ [] := Transcript.rid_isSome.1 (e2 ▸ Transcript.rid_isSome.2 hp)
    obtain ⟨q', hq'⟩ := List.getLast?_isSome.2 hp' |> Option.isSome_iff_exists.1
    have n1 := ((hw.runs c a ha).nonce q hq).1; have n2 := ((hw.runs n a' ha').nonce q' hq').1
    simp only [Transcript.sid, hq, hq', Option.map_some, Option.some.injEq, Prod.mk.injEq] at e2
    have m := (hw.runs c a ha).task.2
    have := congrFun e2.2.1 a.party
    rw [e2.1, if_pos m, if_pos m, n1, ← e1, n2] at this
    exact Sum.inl.inj (Option.some.inj this)
  · rw [late_length, late_tables, late_countP _ fun a b r => by rw [r.transcript]]
    exact hw.count
  · rw [late_tables] at hI
    obtain ⟨a, m, h⟩ := hw.drawn I hI
    obtain ⟨b, m', r⟩ := late_mem (ρ := ρ) (x := x) m
    exact ⟨b, m', by rwa [r.transcript]⟩
  · have one {a b : PrepRun G} (r : Renames a b) : (∃ n y, b.log.reverse[n]? = some y ∧ b.party ∈ y.1.echo ∧ τ = (b.party, b.transcript.upto n, y.2.entry)) ↔
        ∃ n y, a.log.reverse[n]? = some y ∧ a.party ∈ y.1.echo ∧ τ = (a.party, a.transcript.upto n, y.2.entry) := by
      refine exists_congr fun n => ?_
      have e1 := congrArg (·.reverse[n]?) r.steps; have e2 := congrArg (·.reverse[n]?) r.entries
      simp only [← List.map_reverse, List.getElem?_map] at e1 e2
      rw [r.party, r.transcript]
      rcases e : a.log.reverse[n]? with _ | y <;> rcases e' : b.log.reverse[n]? with _ | y' <;> rw [e, e'] at e1 e2 <;> simp at e1 e2 ⊢
      rw [e1, e2]
    rw [late_tags, hw.tags]
    exact ⟨fun ⟨a, m, h⟩ => let ⟨b, m', r⟩ := late_mem m; ⟨b, m', (one r).2 h⟩, fun ⟨b, m, h⟩ => let ⟨a, m', r⟩ := late_mem_back m; ⟨a, m', (one r).1 h⟩⟩
  · rw [late_committed]
    refine ⟨hw.passed.1, fun I => (hw.passed.2 I).trans ⟨fun ⟨a, m, h⟩ => ?_, fun ⟨b, m, h⟩ => ?_⟩⟩
    · obtain ⟨b, m', r⟩ := late_mem (ρ := ρ) (x := x) m; exact ⟨b, m', by rwa [r.transcript, r.result]⟩
    · obtain ⟨a, m', r⟩ := late_mem_back m; exact ⟨a, m', by rwa [r.transcript, r.result] at h⟩
theorem late_idle (idle : w.Idle) : (w.late ρ x).Idle := fun _ m hb =>
  let ⟨a, m', r⟩ := late_mem_back m; r.wait.trans (idle a m' (r.party ▸ hb))
/-- The messages of one run are those of its values before the names exactly if they are after them. -/
theorem rename_seenF (f : a.log.reverse.map (·.1) = (steps ρ a).sent a.transcript.gots) : (∀ z ∈ (a.rename ρ y).log, z.2 = z.1.body (w.own (a.rename ρ y))) ↔ ∀ z ∈ a.log, z.2 = z.1.body (w.own a) := by
  unfold PrepRun.rename; dsimp only; split_ifs with h
  swap; · rfl
  obtain ⟨i, ⟨t, past⟩, own, log, wait, res⟩ := a
  obtain ⟨r, rfl⟩ := List.length_eq_one_iff.1 h.1
  have k : t.slots = 0 := by cases t <;> first | rfl | exact absurd rfl h.2.2
  have s := f
  simp only [steps, Plan.party, Transcript.gots, exchange, bind, PartySteps.bind, k, List.reverse_singleton, List.map_singleton, PartySteps.sent,
    ne_eq, not_true, if_false] at s
  obtain ⟨y₀, y₁, rfl, e₀, e₁⟩ : ∃ y₀ y₁, log = [y₁, y₀] ∧ y₀.1 = {} ∧ y₁.1 = { body := fun o => { deal := fun b => (ρ t).entry t i o b } } := by
    obtain ⟨y₀, l, e, e₀, s⟩ := List.map_eq_cons_iff.1 s
    obtain ⟨y₁, l', rfl, e₁, s⟩ := List.map_eq_cons_iff.1 s
    cases List.map_eq_nil_iff.1 s
    exact ⟨y₀, y₁, List.reverse_eq_iff.1 e, e₀, e₁⟩
  simp only [List.modifyHead_cons, List.forall_mem_cons, e₀, e₁, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine and_congr_left' ?_
  have e (d j) := entry_added (ρ t) t i (w.own ⟨i, ⟨t, [r]⟩, own, [y₁, y₀], wait, res⟩)
    (w.own ⟨i, ⟨t, [r]⟩, ({ own.1 with named := renamed own.1.named y }, own.2), [], wait, res⟩) ⟨fun j => (own.1.named j).getD 0, 0, 0⟩
    ⟨fun j => (renamed own.1.named y j).getD 0, 0, 0⟩ d j fun k => by
      simp only [World.own, renamed]; split_ifs <;> simp
  obtain ⟨_, m⟩ := y₁
  constructor <;> intro u
  · have v := congrArg Message.deal u
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := m
    simp only [Message.mk.injEq] at u ⊢
    refine ⟨u.1, u.2.1, u.2.2.1, funext₂ fun d j => ?_, u.2.2.2.2⟩
    exact add_right_cancel ((congrFun₂ v d j).trans (e d j))
  · have v := congrArg Message.deal u
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := m
    simp only [Message.mk.injEq] at u ⊢
    exact ⟨u.1, u.2.1, u.2.2.1, funext₂ fun d j => (congrArg (· + _) (congrFun₂ v d j)).trans (e d j).symm, u.2.2.2.2⟩
theorem late_seenF (hw : w.TidyF ρ) : (w.late ρ x).Seen ↔ w.Seen := by
  have one {n a} (h : w.runs[n]? = some a) : (∀ z ∈ (lateRun ρ x n a).log, z.2 = z.1.body ((w.late ρ x).own (lateRun ρ x n a))) ↔
      ∀ z ∈ a.log, z.2 = z.1.body (w.own a) := by
    simp only [own_late]; unfold lateRun; split
    · split_ifs; exacts [rename_seenF (hw.runs n a h).sent, Iff.rfl]
    · rfl
  refine ⟨fun h a m => ?_, fun h b m => ?_⟩
  · obtain ⟨n, e⟩ := List.mem_iff_getElem?.1 m
    exact (one e).1 (h _ (List.mem_of_getElem? (by rw [late_get, e]; rfl)))
  · obtain ⟨n, e⟩ := List.mem_iff_getElem?.1 m
    obtain ⟨a, e', -, rfl⟩ := late_back e
    exact (one e').2 (h a (List.mem_of_getElem? e'))
end
theorem late_tidy' (h : z.Tidy) : (z.late x).Tidy := by
  rw [late_eq]
  let _ := Bad.of z.fallen
  exact ⟨h.nodup, h.bears, late_tidyF h.tidy h.idle, late_idle h.idle⟩
theorem late_sane' (h : z.Sane) : (z.late x).Sane := by
  refine ⟨late_tidy' h.toTidy, ?_⟩
  rw [late_eq]
  let _ := Bad.of z.fallen
  exact (late_seenF h.tidy).2 h.seen
end MoulinMajority.Adaptive.Late
