import MoulinHelped.Adaptive.Proof.SplitBackBook
import MoulinHelped.Adaptive.Proof.SplitBaseGrown
/-! # The points of a new party are fixed once the resharing has passed its commit point -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Apart
variable {G : Setup} {g : Oracles} {z z' : Stand G} {I : SessionId G} {j : Party G} {no : ℕ} {t : Task G}

theorem ids_get (h : (ids z)[no]? = some I) : ∃ y, z.w.committed[no]? = some y ∧ y.1 = I := by
  rwa [ids, List.getElem?_map, Option.map_eq_some_iff] at h
/-- Some run has passed in each of these sessions. -/
theorem ids_run (T : z.Tidy) (h : (ids z)[no]? = some I) : ∃ a ∈ z.w.runs, ∃ κ, a.result = some κ ∧ a.transcript.sid = some I := by
  let _ := Bad.of z.fallen
  obtain ⟨a, ha, s, k⟩ := (T.tidy.passed.2 I).1 (List.mem_of_getElem? h)
  exact ⟨a, ha, _, (Option.some_get k).symm, s⟩
theorem mate_of (fit : G.Fit) (T : z.Tidy) {a : PrepRun G} {κ} (ha : a ∈ z.w.runs) (kept : a.result = some κ) (sid : a.transcript.sid = some I)
    (hj : j ∈ I.1.receivers) (up : j ∉ z.fallen) : ∃ b, z.w.peerRun a.transcript j = some b := by
  let _ := Bad.of z.fallen
  obtain ⟨b, m⟩ := T.tidy.locked (T.ok fit) ha kept (j := j)
    (mem_sdiff.2 ⟨mem_union_right _ (sid_task sid ▸ hj), by rwa [corrupt_of]⟩)
  exact ⟨b, m.mate⟩
theorem masks_eq (h : (ids z)[no]? = some I) {d : Transcript G} (sid : d.sid = some I) {b} (hb : z.w.peerRun d j = some b) :
    masks z no j = I.1.plan.points I.1 j (@World.holds (Bad.of z.fallen) G z.w d j) true := by
  obtain ⟨y, hy, rfl⟩ := ids_get h
  have e : (z.w.runs.find? fun b => b.party = j ∧ b.transcript.sid = some y.1) = z.w.peerRun d j := by
    unfold World.peerRun
    congr 1
    funext b
    rw [sid]
    exact decide_eq_decide.2 ⟨fun x => ⟨x.1, by rw [x.2]; rfl, x.2⟩, fun x => ⟨x.1, x.2.2⟩⟩
  simp only [masks, hy, Option.elim, e, World.holds, hb]
theorem masks_step (fit : G.Fit) (T : z.Tidy) (h : Went g z z') (hI : (ids z)[no]? = some I) (hj : j ∈ I.1.receivers) (up : j ∉ z'.fallen) :
    masks z' no j = masks z no j := by
  have T' := h.tidy T
  obtain ⟨a, ha, κ, kept, sid⟩ := ids_run T hI
  obtain ⟨b, hb⟩ := mate_of fit T ha kept sid hj fun x => up (h.fallen x)
  rw [masks_eq hI sid hb]
  rcases h.steps with ⟨i, -, rfl⟩ | st
  · rw [masks_eq (z := z.without i) hI sid (without_mate.trans (by rw [hb]; rfl)), without_holds]
  · obtain ⟨b', hb'⟩ := mate_of fit T' (kept_stays T st ha (by rw [kept]; rfl)) kept sid hj up
    rw [masks_eq (ids_step T st hI) sid hb', show z'.fallen = z.fallen from congrArg List.toFinset st.1, T.holds_step fit st ha kept]
/-- A party gets a run in a session by its entry alone. -/
theorem Turn.has (h : Turn g z z') (p : Has z'.s no j) : Has z.s no j ∨ ∃ c a b κ I e u, z.Steps z' ∧ Passes z z' c a b κ I e ∧
    z'.s = (enterOf g e z.s u).2 ∧ e.party = j ∧ e.runNo = no := by
  let _ := Bad.of z.fallen
  obtain ⟨x, hx, e1, e2⟩ := p
  have old {a} (ha : a ∈ z.s.runs) (f : From a x) : Has z.s no j := ⟨a, ha, f.party.symm.trans e1, f.no.symm.trans e2⟩
  cases h with
  | quiet _ _ e => exact .inl (old (e ▸ hx) (.refl x))
  | fall i =>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact .inl (old ha (by split_ifs <;> exact ⟨rfl, rfl, rfl, List.suffix_rfl⟩))
  | next c r p =>
    left
    rcases (next_form (g := g) z.s c r p).2 with e | ⟨a, ha, e | ⟨P, -, e⟩⟩ <;> rw [show State.runs _ = _ from e] at hx
    · exact old hx (.refl x)
    all_goals rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    exacts [old hx (.refl x), old (List.mem_of_getElem? ha) (from_took a r), old hx (.refl x),
      old (List.mem_of_getElem? ha) ((from_took a r).trans (from_ended ..))]
  | signs s o π S =>
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hx
    exact .inl ((S.runs n x hn).elim (fun y => old (List.mem_of_getElem? y) (.refl x)) fun ⟨a, ha, _, f⟩ => old ha f)
  | enter _ c a b κ I e u st P es =>
    rw [es, (enter_form e z.s u).1] at hx
    refine (List.mem_append.1 hx).imp (old · (.refl x)) fun m => ?_
    obtain rfl := List.mem_singleton.1 m
    exact ⟨c, a, b, κ, I, e, u, st, P, es, (from_ended ..).party.symm.trans e1, (from_ended ..).no.symm.trans e2⟩
section
variable {c : ℕ} {a b : PrepRun G} {κ : PrepResult G} {e : Entry G} {u : Vals}
theorem Passes.before (P : Passes z z' c a b κ I e) (fit : G.Fit) (T' : z'.Tidy) : a.transcript.sid = some I := by
  let _ := Bad.of z'.fallen
  obtain ⟨n, -, f⟩ := Fallen.fine_of_mem T'.tidy P.mem
  have long := (Fallen.kept_long (T'.ok fit) f P.kept.1).1
  obtain ⟨-, tk, r, e⟩ := P.same
  rw [e, List.length_cons] at long
  exact (Fallen.sid_of_suffix tk (e ▸ List.suffix_cons ..) (List.ne_nil_of_length_pos (by omega))).symm.trans P.kept.2.2
/-- The points with which a new party enters are its masks. -/
theorem Passes.points (P : Passes z z' c a b κ I e) (B' : Book z') (st : z.Steps z') (es : z'.s = (enterOf g e z.s u).2)
    (hj : e.party ∈ I.1.receivers) (new : ¬ Has z.s e.runNo e.party) : points z'.s e.runNo e.party =
      Pi.single .keyMask (cut (5912, 2608) (masks z' e.runNo e.party)) + Pi.single .tagTest (skip (5912, 2608) (masks z' e.runNo e.party)) := by
  let _ := Bad.of z'.fallen
  obtain ⟨h1, h2, h3⟩ := P.facts
  obtain ⟨n, -, f⟩ := Fallen.fine_of_mem B'.tidy.tidy P.mem
  have tk := sid_task P.kept.2.2
  have ne : b.transcript.task.receivers ≠ ∅ := tk ▸ ne_empty_of_mem hj
  have plain := Task.plain_of_new ne
  have hκ := (stage_kept ((member_done plain).1 ((f.kept κ).1 P.kept.1))).2 ne
  have mate := (f.mate (sid_long P.kept.2.2)).1
  have out : e.out .keyMask = masks z' e.runNo e.party := by
    obtain ⟨v, hv, look⟩ := lookup_idxOf (List.mem_of_getElem? h3)
    have zero : v = 0 := B'.zero _ (List.mem_of_getElem? hv)
    rw [masks_eq h3 P.kept.2.2 (h1 ▸ mate), h1, P.entry, ← show z'.fallen = z.fallen from congrArg List.toFinset st.1, hκ, tk]
    simp only [World.entryAt, look, zero, Option.getD_some, Pi.add_apply, Pi.zero_apply, add_zero, World.holds, mate, Option.elim,
      Pi.single_eq_of_ne (show Output.keyMask ≠ .pad from nofun)]
    rfl
  have find : z'.s.sharesOf e.runNo e.party = (ended g (e.run z.s u) e.flow).own.2 := by
    have none : (z.s.runs.find? fun b => b.party = e.party ∧ b.own.1 = e.runNo) = none :=
      List.find?_eq_none.2 fun x hx p => new ⟨x, hx, of_decide_eq_true p⟩
    rw [State.sharesOf, es, (enter_form e z.s u).1, List.find?_append, none, Option.none_or,
      List.find?_cons_of_pos]
    · rfl
    · exact decide_eq_true ⟨(from_ended ..).party, (from_ended ..).no⟩
  have ok := f.task.1
  rw [Rift.points, find, ← out]
  rw [Transcript.after_plain plain] at h2
  rw [tk, ← h2] at hj
  rw [← h2] at ok ne
  obtain ⟨i, ⟨k, past⟩, m, of, told, o⟩ := e
  rcases k with _ | _ | ⟨S, key, ρ⟩
  · exact absurd rfl ne
  · exact absurd rfl ne
  have off : i ∉ S := disjoint_right.1 (disjoint_old_new ok) hj
  funext y
  show strip (fill (.reshare S key ρ) i _ o + Pi.single .wideMask u) y = _
  cases y <;> simp [strip, fill, off]
end
/-- The points of a new party that stands do not move. -/
theorem soon_step (fit : G.Fit) (B : Book z) (h : Went g z z') (hI : (ids z)[no]? = some I) (hj : j ∈ I.1.receivers) (up : j ∉ z'.fallen) :
    soon z' no j = soon z no j := by
  have gr := (grown G g).1 z z' h
  have m := masks_step fit B.tidy h hI hj up
  unfold soon
  by_cases p : Has z.s no j
  · rw [if_pos p, if_pos (gr.has p), gr.points no j p]
  rw [if_neg p, ← m]
  split_ifs with p'
  · obtain ⟨c, a, b, κ, J, e, u, st, P, es, rfl, rfl⟩ := ((B.turn h).has p').resolve_left p
    obtain rfl : J = I := Option.some.inj (P.facts.2.2.symm.trans (ids_step B.tidy st hI))
    exact P.points (B.step h) st es hj p
  · rfl
theorem owed_back (fit : G.Fit) (B : Book z) (h : Went g z z') (hI : (ids z)[no]? = some I) (hj : j ∈ I.1.receivers) (up : j ∉ z'.fallen)
    (ne : t.receivers ≠ ∅) (p : Owed z' no t j) : Owed z no t j := by
  have T' := h.tidy B.tidy
  obtain ⟨y, hy, rfl⟩ := ids_get hI
  rcases p with p | ⟨-, y', hy', b, hb, pb, sb, wb⟩
  · refine ((B.turn h).has p).imp_right fun ⟨c, a, b, κ, J, e, u, st, P, _, e1, e2⟩ => ?_
    obtain rfl : J = y.1 := Option.some.inj (P.facts.2.2.symm.trans (e2 ▸ ids_step B.tidy st hI))
    exact ⟨ne, y, hy, a, List.mem_of_getElem? P.old.1, P.same.1.symm.trans (P.facts.1.symm.trans e1), P.before fit T', P.old.2⟩
  refine .inr ⟨ne, y, hy, ?_⟩
  rcases h.steps with ⟨i, -, rfl⟩ | st
  · obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    refine ⟨a, ha, pb, sb, ?_⟩
    change (if a.party = i then none else a.wait).isSome at wb
    split_ifs at wb
    · cases wb
    · exact wb
  let _ := Bad.of z.fallen
  obtain ⟨y'', h'', e⟩ := ids_get (ids_step B.tidy st hI)
  obtain rfl : y'' = y' := Option.some.inj (h''.symm.trans hy')
  obtain ⟨a, ha, κ, kept, sid⟩ := ids_run B.tidy hI
  obtain ⟨m, hm⟩ := mate_of fit B.tidy ha kept sid hj fun x => up (h.fallen x)
  obtain ⟨mem, pm, some, sm⟩ := mate_spec hm
  refine ⟨m, mem, pm, sm.trans sid, ?_⟩
  obtain ⟨c, hc⟩ := List.getElem?_of_mem mem
  obtain ⟨m', hm', o⟩ := (B.tidy.grows st).runs c m hc
  have s' := (Fallen.sid_of_suffix o.2.1 o.2.2.1 (sid_long (sm.trans sid))).trans (sm.trans sid)
  obtain rfl : m' = b := @named_unique (Bad.of z'.fallen) G _ _ _ (@World.TidyF.named G (Bad.of z'.fallen) _ _ T'.tidy) (List.mem_of_getElem? hm') hb
    (o.1.trans (pm.trans pb.symm)) (by rw [s']; rfl) (s'.trans (e ▸ sb.symm))
  by_contra w
  rw [o.2.2.2.2.2.2.2 (Option.not_isSome_iff_eq_none.1 w)] at wb
  exact w wb
end MoulinHelped.Adaptive.Rift
