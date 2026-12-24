import MoulinHelped.LateNames.Proof.Plan
/-! # What the late names change -/
noncomputable section
namespace MoulinHelped
open MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {ρ : Task G → Plan} {w : World G} {x : Move G} {a b : PrepRun G} {y : Names G}

/-- The run number n after the names of the move x. -/
def lateRun (ρ : Task G → Plan) (x : Move G) (n : ℕ) (a : PrepRun G) : PrepRun G := match x with
  | .reply c _ p => if c = n then a.rename ρ p.named else a
  | _ => a
theorem late_tables : (w.late ρ x).tables = w.tables := by cases x <;> rfl
theorem late_tags : (w.late ρ x).tags = w.tags := by cases x <;> rfl
theorem late_committed : (w.late ρ x).committed = w.committed := by cases x <;> rfl
theorem late_get (n : ℕ) : (w.late ρ x).runs[n]? = (w.runs[n]?).map (lateRun ρ x n) := by
  cases x with
  | reply c r p => simp only [World.late, List.getElem?_modify]; cases w.runs[n]? <;> rfl
  | _ => exact Option.map_id'.symm
theorem late_runs : (w.late ρ x).runs = w.runs.mapIdx (lateRun ρ x) :=
  List.ext_getElem? fun n => by rw [late_get, List.getElem?_mapIdx]
theorem late_length : (w.late ρ x).runs.length = w.runs.length := by rw [late_runs, List.length_mapIdx]
theorem late_as_runs : w.late ρ x = { w with runs := w.runs.mapIdx (lateRun ρ x) } := by rw [← late_runs]; cases x <;> rfl
/-- b is a but for the names of corrupt parties and the logged deal, in a key generation or resharing that waits for reply 2. -/
structure Renames (a b : PrepRun G) : Prop where
  (party : b.party = a.party) (transcript : b.transcript = a.transcript) (wait : b.wait = a.wait) (result : b.result = a.result)
  (steps : b.log.map (·.1) = a.log.map (·.1)) (entries : b.log.map (·.2.entry) = a.log.map (·.2.entry))
  (received : b.own.1.received = a.own.1.received) (dither : b.own.2 = a.own.2) (honest : ∀ j ∉ G.corrupt, b.own.1.named j = a.own.1.named j)
  same : b = a ∨ a.transcript.past.length = 1 ∧ a.wait.isSome ∧ ¬ a.transcript.task matches .batch ..
  grows : ∀ j, a.own.1.named j ≠ none → b.own.1.named j ≠ none
theorem Renames.refl (a : PrepRun G) : Renames a a := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, .inl rfl, fun _ => id⟩
theorem rename_renames : Renames a (a.rename ρ y) := by
  unfold PrepRun.rename; dsimp only; split_ifs with h
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, fun j hj => if_neg hj, .inr h, fun j e => ?_⟩
    · cases a.log <;> rfl
    · cases a.log <;> rfl
    · show renamed a.own.1.named y j ≠ none
      unfold renamed; split_ifs
      · cases y j; exacts [e, nofun]
      · exact e
  · exact .refl a
theorem lateRun_renames (n : ℕ) : Renames a (lateRun ρ x n a) := by
  unfold lateRun; split
  · split_ifs; exacts [rename_renames, .refl a]
  · exact .refl a
theorem Renames.eq_of (h : Renames a b) (u : a.transcript.past.length ≠ 1 ∨ a.wait = none ∨ a.transcript.task matches .batch ..) : b = a :=
  h.same.resolve_right fun ⟨h1, h2, h3⟩ => by
    rcases u with u | u | u
    exacts [u h1, by simp [u] at h2, h3 u]
theorem late_some {n : ℕ} (h : w.runs[n]? = some a) : ∃ b, (w.late ρ x).runs[n]? = some b ∧ Renames a b :=
  ⟨_, by rw [late_get, h]; rfl, lateRun_renames n⟩
theorem late_back {n : ℕ} (h : (w.late ρ x).runs[n]? = some b) : ∃ a, w.runs[n]? = some a ∧ Renames a b ∧ b = lateRun ρ x n a := by
  rw [late_get] at h
  obtain ⟨a, e, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨a, e, lateRun_renames n, rfl⟩
theorem late_member (h : a ∈ w.runs) : ∃ b ∈ (w.late ρ x).runs, Renames a b :=
  let ⟨_, e⟩ := List.mem_iff_getElem?.1 h; let ⟨b, e', r⟩ := late_some (ρ := ρ) (x := x) e; ⟨b, List.mem_of_getElem? e', r⟩
theorem late_mem_back (h : b ∈ (w.late ρ x).runs) : ∃ a ∈ w.runs, Renames a b :=
  let ⟨_, e⟩ := List.mem_iff_getElem?.1 h; let ⟨a, e', r, _⟩ := late_back e; ⟨a, List.mem_of_getElem? e', r⟩
theorem late_index (d : Transcript G) : (w.late ρ x).index d = w.index d := by simp only [World.index, late_tables]
theorem find_renames {l l' : List (PrepRun G)} (h : List.Forall₂ Renames l l') (p : PrepRun G → Bool) (hp : ∀ a b, Renames a b → p b = p a) :
    Option.Rel Renames (l.find? p) (l'.find? p) := by
  induction h with
  | nil => exact .none
  | cons r _ ih =>
    rw [List.find?_cons, List.find?_cons, hp _ _ r]
    split
    exacts [.some r, ih]
theorem late_forall : List.Forall₂ Renames w.runs (w.late ρ x).runs :=
  List.forall₂_iff_get.2 ⟨late_length.symm, fun n h h' => by
    obtain ⟨b, e, r⟩ := late_some (ρ := ρ) (x := x) (List.getElem?_eq_getElem h)
    rw [List.getElem?_eq_getElem h'] at e; cases e; exact r⟩
theorem late_peer (d : Transcript G) (j : Party G) : Option.Rel Renames (w.peerRun d j) ((w.late ρ x).peerRun d j) :=
  find_renames late_forall _ fun a b r => by rw [r.party, r.transcript]
theorem late_countP (p : PrepRun G → Bool) (hp : ∀ a b, Renames a b → p b = p a) : (w.late ρ x).runs.countP p = w.runs.countP p := by
  have h := late_forall (ρ := ρ) (x := x) (w := w)
  generalize (w.late ρ x).runs = l' at h
  generalize w.runs = l at h
  induction h with
  | nil => rfl
  | cons r _ ih => rw [List.countP_cons, List.countP_cons, ih, hp _ _ r]
theorem late_differ (r : Renames a b) (ha : a.party ∉ G.corrupt) {j : Party G} (hj : j ∉ G.corrupt) :
    (w.late ρ x).KeysDiffer b j ↔ w.KeysDiffer a j := by
  unfold World.KeysDiffer
  rw [r.honest j hj, r.transcript, r.party]
  refine or_congr_right ?_
  have := late_peer (ρ := ρ) (x := x) (w := w) a.transcript j
  generalize w.peerRun a.transcript j = u at this
  generalize (w.late ρ x).peerRun a.transcript j = u' at this
  cases this with
  | none => simp
  | some r' => simp [r'.honest _ ha]
theorem late_differs (r : Renames a b) {j : Party G} (k : w.KeysDiffer a j) : (w.late ρ x).KeysDiffer b j := by
  unfold World.KeysDiffer at k ⊢
  rw [r.transcript, r.party]
  refine k.imp (r.grows j) fun ⟨c, hc, n⟩ => ?_
  have := late_peer (ρ := ρ) (x := x) (w := w) a.transcript j
  rw [Option.mem_def.1 hc] at this
  generalize (w.late ρ x).peerRun a.transcript j = u' at this
  cases this with | some r' => exact ⟨_, rfl, r'.grows _ n⟩
theorem late_fine {c : ℕ} (f : w.Fine ρ c a) (r : Renames a b) (hb : (w.late ρ x).runs[c]? = some b)
    (u : ∀ n a', w.runs[n]? = some a' → a'.party = a.party → a'.transcript.sid = a.transcript.sid → a.transcript.past ≠ [] → n = c) :
    (w.late ρ x).Fine ρ c b := by
  have hc : a.party ∉ G.corrupt := (mem_sdiff.1 f.task.2).2
  have st : steps ρ b = steps ρ a := by simp only [steps, r.party, r.transcript]
  have at' (n : ℕ) (y) (h : b.log.reverse[n]? = some y) : ∃ y', a.log.reverse[n]? = some y' ∧ y'.1 = y.1 ∧ y'.2.entry = y.2.entry := by
    have e1 := congrArg (·.reverse[n]?) r.steps; have e2 := congrArg (·.reverse[n]?) r.entries
    simp only [← List.map_reverse, List.getElem?_map, h, Option.map_some] at e1 e2
    rcases e : a.log.reverse[n]? with _ | y'
    · simp [e] at e1
    · rw [e] at e1 e2; exact ⟨y', rfl, (Option.some.inj e1).symm, (Option.some.inj e2).symm⟩
  refine ⟨by rw [r.transcript, r.party]; exact f.task, by rw [r.transcript, r.party, late_length]; exact f.nonce, fun hp => ?_, ?_,
    by rw [r.wait, st, r.transcript]; exact f.wait, by rw [r.result, st, r.transcript]; exact f.kept, ?_, fun n q y hq hy => ?_, ?_⟩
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
    exact ⟨this.1, fun j hj => ⟨fun hn k => (this.2 j hj).1 hn ((late_differ r hc (mem_sdiff.1 hj).2).1 k), (this.2 j hj).2⟩⟩
  · rw [r.transcript, r.party, r.received, r.dither]
    refine ⟨fun h => ?_, f.early.2.1, f.early.2.2.1, fun j hj h => f.early.2.2.2 j hj (r.honest j hj ▸ h)⟩
    rw [r.eq_of (.inl (by omega))]; exact f.early.1 h
theorem late_tidy (hw : w.Tidy ρ) : (w.late ρ x).Tidy ρ := by
  refine ⟨fun c b hb => ?_, ?_, by rw [late_tables]; exact hw.tables, fun τ => ?_, ?_⟩
  · obtain ⟨a, ha, r, -⟩ := late_back hb
    refine late_fine (hw.runs c a ha) r hb fun n a' ha' e1 e2 hp => ?_
    obtain ⟨q, hq⟩ := List.getLast?_isSome.2 hp |> Option.isSome_iff_exists.1
    have hp' : a'.transcript.past ≠ [] := Transcript.rid_isSome.1 (e2 ▸ Transcript.rid_isSome.2 hp)
    obtain ⟨q', hq'⟩ := List.getLast?_isSome.2 hp' |> Option.isSome_iff_exists.1
    have n1 := ((hw.runs c a ha).nonce q hq).1; have n2 := ((hw.runs n a' ha').nonce q' hq').1
    simp only [Transcript.sid, hq, hq', Option.map_some, Option.some.injEq, Prod.mk.injEq] at e2
    have m := (mem_sdiff.1 (hw.runs c a ha).task.2).1
    have := congrFun e2.2.1 a.party
    rw [e2.1, if_pos m, if_pos m, n1, ← e1, n2] at this
    exact Sum.inl.inj (Option.some.inj this)
  · rw [late_length, late_tables, late_countP _ fun a b r => by rw [r.transcript]]
    exact ⟨hw.count.1, hw.count.2.1, fun t => (late_countP _ fun a b r => by rw [r.transcript, r.party]).trans_le (hw.count.2.2 t)⟩
  · have one {a b : PrepRun G} (r : Renames a b) : (∃ n y, b.log.reverse[n]? = some y ∧ b.party ∈ y.1.echo ∧ τ = (b.party, b.transcript.upto n, y.2.entry)) ↔
        ∃ n y, a.log.reverse[n]? = some y ∧ a.party ∈ y.1.echo ∧ τ = (a.party, a.transcript.upto n, y.2.entry) := by
      refine exists_congr fun n => ?_
      have e1 := congrArg (·.reverse[n]?) r.steps; have e2 := congrArg (·.reverse[n]?) r.entries
      simp only [← List.map_reverse, List.getElem?_map] at e1 e2
      rw [r.party, r.transcript]
      rcases e : a.log.reverse[n]? with _ | y <;> rcases e' : b.log.reverse[n]? with _ | y' <;> rw [e, e'] at e1 e2 <;> simp at e1 e2 ⊢
      rw [e1, e2]
    rw [late_tags, hw.tags]
    exact ⟨fun ⟨a, m, h⟩ => let ⟨b, m', r⟩ := late_member m; ⟨b, m', (one r).2 h⟩, fun ⟨b, m, h⟩ => let ⟨a, m', r⟩ := late_mem_back m; ⟨a, m', (one r).1 h⟩⟩
  · rw [late_committed]
    refine ⟨hw.passed.1, fun I => (hw.passed.2 I).trans ⟨fun ⟨a, m, h⟩ => ?_, fun ⟨b, m, h⟩ => ?_⟩⟩
    · obtain ⟨b, m', r⟩ := late_member (ρ := ρ) (x := x) m; exact ⟨b, m', by rwa [r.transcript, r.result]⟩
    · obtain ⟨a, m', r⟩ := late_mem_back m; exact ⟨a, m', by rwa [r.transcript, r.result] at h⟩
/-- The deal is additive in the streams. -/
theorem entry_added (P : Plan) (t : Task G) (i : Party G) (o o' u u' : PartyState G) (d : Bool) (j : Party G)
    (h : ∀ k, (o'.streams k).1 = (o.streams k).1 + ((u'.streams k).1 - (u.streams k).1)) :
    P.entry t i o' d j = P.entry t i o d j + (P.entry t i u' d j - P.entry t i u d j) := by
  unfold Plan.entry; split_ifs
  swap; · simp
  have n (f g g' : Fin (2 ^ 21) → Twin) : nth (f + (g - g')) = nth f + (nth g - nth g') := by
    funext k; simp only [nth, Pi.add_apply, Pi.sub_apply]; split_ifs <;> simp
  funext k
  simp only [cut, PartyState.curve, MoulinMajority.through, h, Pi.add_apply, Pi.sub_apply, n, smul_add, smul_sub, sum_add_distrib, sum_sub_distrib]
  ext <;> simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub] <;> split_ifs <;> ring
theorem own_late : (w.late ρ x).own b = w.own b := by simp only [World.own, late_tables]
/-- The messages of one run are those of its values before the names exactly if they are after them. -/
theorem rename_seen {c : ℕ} (f : w.Fine ρ c a) : (∀ z ∈ (a.rename ρ y).log, z.2 = z.1.body (w.own (a.rename ρ y))) ↔ ∀ z ∈ a.log, z.2 = z.1.body (w.own a) := by
  unfold PrepRun.rename; dsimp only; split_ifs with h
  swap; · rfl
  obtain ⟨i, ⟨t, past⟩, own, log, wait, res⟩ := a
  obtain ⟨r, rfl⟩ := List.length_eq_one_iff.1 h.1
  have k : t.slots = 0 := by cases t <;> first | rfl | exact absurd rfl h.2.2
  have s := f.sent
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
theorem late_seen (hw : w.Tidy ρ) : (w.late ρ x).Seen ↔ w.Seen := by
  have one {n a} (h : w.runs[n]? = some a) : (∀ z ∈ (lateRun ρ x n a).log, z.2 = z.1.body ((w.late ρ x).own (lateRun ρ x n a))) ↔
      ∀ z ∈ a.log, z.2 = z.1.body (w.own a) := by
    simp only [own_late]; unfold lateRun; split
    · split_ifs; exacts [rename_seen (hw.runs n a h), Iff.rfl]
    · rfl
  refine ⟨fun h a m => ?_, fun h b m => ?_⟩
  · obtain ⟨n, e⟩ := List.mem_iff_getElem?.1 m
    exact (one e).1 (h _ (List.mem_of_getElem? (by rw [late_get, e]; rfl)))
  · obtain ⟨n, e⟩ := List.mem_iff_getElem?.1 m
    obtain ⟨a, e', -, rfl⟩ := late_back e
    exact (one e').2 (h a (List.mem_of_getElem? e'))
theorem late_sane (hw : w.Sane ρ) : (w.late ρ x).Sane ρ := ⟨late_tidy hw.toTidy, (late_seen hw.toTidy).2 hw.seen⟩
/-- The names commute with each change of tables and of the list of commits. -/
theorem late_with (T C) : World.late ρ { w with tables := T, committed := C } x = { w.late ρ x with tables := T, committed := C } := by cases x <;> rfl
theorem late_bump (I D) : (w.bump I D).late ρ x = (w.late ρ x).bump I D := by cases x <;> rfl
theorem putRun_late (k ω n) : (w.late ρ x).putRun k ω (lateRun ρ x n a) = lateRun ρ x n (w.putRun k ω a) := by
  have r := lateRun_renames (ρ := ρ) (x := x) (a := a) n
  have d : (w.late ρ x).Drew k (lateRun ρ x n a) ↔ w.Drew k a := by simp only [World.Drew, r.party, r.transcript, late_index]
  unfold World.putRun
  by_cases h : w.Drew k a
  · have u : a.transcript.past.length ≠ 1 := by have := h.2.2.1; omega
    rw [if_pos (d.2 h), if_pos h, r.eq_of (.inl u)]
    exact ((lateRun_renames (a := { a with own := (a.own.1, ω.dith a.party) }) n).eq_of (.inl u)).symm
  · rw [if_neg fun v => h (d.1 v), if_neg h]
theorem late_put (k ω) : (w.put k ω).late ρ x = (w.late ρ x).put k ω := by
  have e : ((w.put k ω).late ρ x).runs = ((w.late ρ x).put k ω).runs := List.ext_getElem? fun n => by
    rw [late_get, post_put_get, post_put_get, late_get]
    rcases w.runs[n]? with _ | a
    exacts [rfl, congrArg some (putRun_late ..).symm]
  rw [late_as_runs, ← late_runs, e]
  cases x <;> rfl
theorem late_explains {k ω₀} (hG : G.Ok) (h : w.Explains ρ k ω₀) (ω) : (w.late ρ x).Explains ρ k ω ↔ w.Explains ρ k ω := by
  have t : (w.put k ω).Tidy ρ := by have := tidy_put k ω hG h.toTidy; rwa [put_put] at this
  rw [World.Explains, World.Explains, ← late_put]
  exact ⟨fun u => ⟨t, (late_seen t).1 u.seen⟩, late_sane⟩
/-- Each point of a late step is sane, and is a move from the renamed state. -/
theorem keepsLate (hG : G.Ok) (hρ : Fitting ρ) {U : Above G} (μ : Mode G (Laws U)) (x : Move G) (z : World G × U.σ) (hz : z.1.Sane ρ) :
    ∀ r ∈ (stepLate ρ μ x z).support, r.2.1.Sane ρ ∧ Moves ρ (z.1.late ρ x) x (r.1, r.2.1) := fun r hr =>
  have k := keeps G ρ hG hρ; have m := k.2.2 U μ x _ r hr; ⟨k.2.1 x _ _ (late_sane hz) m, m⟩
end MoulinHelped
