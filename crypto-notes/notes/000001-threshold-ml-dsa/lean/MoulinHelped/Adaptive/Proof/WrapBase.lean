import MoulinHelped.Adaptive.Proof.WrapPair
/-! # What the blank state and the static state show -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {z : Stand G} {w w' : World G} {a a' : PrepRun G} {c : ℕ} {r : Broadcast G} {p : Private G} {slots : List ℕ} {i j : Party G}

/-! ## Lists that agree place by place -/
theorem find_pair {α β : Type} (P : α → Bool) (Q : β → Bool) : ∀ (l : List α) (l' : List β), l'.length = l.length →
    (∀ (c : ℕ) a a', l[c]? = some a → l'[c]? = some a' → P a = Q a') → l.find? P = none ∧ l'.find? Q = none ∨
      ∃ (c : ℕ) (a : α) (a' : β), l[c]? = some a ∧ l'[c]? = some a' ∧ l.find? P = some a ∧ l'.find? Q = some a'
  | [], [], _, _ => .inl ⟨rfl, rfl⟩
  | [], _ :: _, e, _ => by simp at e
  | _ :: _, [], e, _ => by simp at e
  | x :: l, y :: l', e, h => by
    have h0 := h 0 x y rfl rfl
    cases hx : P x
    · rw [List.find?_cons_of_neg (by simp [hx]), List.find?_cons_of_neg (by simp [← h0, hx])]
      rcases find_pair P Q l l' (by simpa using e) (fun c a a' u v => h (c + 1) a a' u v) with u | ⟨c, a, a', u⟩
      exacts [.inl u, .inr ⟨c + 1, a, a', u⟩]
    · exact .inr ⟨0, x, y, rfl, rfl, List.find?_cons_of_pos hx, List.find?_cons_of_pos (h0 ▸ hx)⟩
theorem countP_pair {α β : Type} (P : α → Bool) (Q : β → Bool) : ∀ (l : List α) (l' : List β), l'.length = l.length →
    (∀ (c : ℕ) a a', l[c]? = some a → l'[c]? = some a' → P a = Q a') → l'.countP Q = l.countP P
  | [], [], _, _ => rfl
  | [], _ :: _, e, _ => by simp at e
  | _ :: _, [], e, _ => by simp at e
  | x :: l, y :: l', e, h => by
    rw [List.countP_cons, List.countP_cons, h 0 x y rfl rfl,
      countP_pair P Q l l' (by simpa using e) fun c a a' u v => h (c + 1) a a' u v]

/-! ## The blank state -/
@[simp] theorem veilP_party : (veilP C a).party = a.party := by unfold veilP; split_ifs <;> rfl
@[simp] theorem veilP_transcript : (veilP C a).transcript = a.transcript := by unfold veilP; split_ifs <;> rfl
@[simp] theorem veilP_own : (veilP C a).own.1 = a.own.1 := by unfold veilP; split_ifs <;> rfl
@[simp] theorem veilP_log : (veilP C a).log = a.log := by unfold veilP; split_ifs <;> rfl
@[simp] theorem veilP_wait : (veilP C a).wait = a.wait := by unfold veilP; split_ifs <;> rfl
@[simp] theorem veilP_result : (veilP C a).result = a.result := by unfold veilP; split_ifs <;> rfl
theorem veilP_in (h : a.party ∈ C) : veilP C a = a := if_pos h
theorem veilP_out (h : a.party ∉ C) : veilP C a = { a with own := (a.own.1, 0) } := if_neg h
theorem veil_fallen : (veil C z).fallen = z.fallen := rfl
theorem veil_runs : (veil C z).w.runs[c]? = (z.w.runs[c]?).map (veilP C) := List.getElem?_map
theorem mate_veil (d : Transcript G) : (veilW C w).peerRun d j = (w.peerRun d j).map (veilP C) := by
  simp only [World.peerRun, veilW, List.find?_map]
  congr 2; funext b; simp
theorem differ_veil : (veilW C w).KeysDiffer (veilP C a) j ↔ w.KeysDiffer a j := by
  simp only [World.KeysDiffer, mate_veil, veilP_own, veilP_transcript, veilP_party, Option.mem_def, Option.map_eq_some_iff]
  refine or_congr_right ⟨fun ⟨_, ⟨b, e, rfl⟩, t⟩ => ⟨b, e, by simpa using t⟩, fun ⟨b, e, t⟩ => ⟨_, ⟨b, e, rfl⟩, by simpa using t⟩⟩
theorem lookup_veil (I : SessionId G) : (veilW C w).tables.lookup I = (w.tables.lookup I).map (veilT C) := by
  simp only [veilW]
  induction w.tables with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨J, T⟩ := y
    simp only [List.map_cons, List.lookup_cons]
    split <;> simp [ih]
theorem hears_veil : hearsAt (veil C z) c r p = hearsAt z c r p := by
  simp only [hearsAt, World.hears, veil_runs]
  rcases z.w.runs[c]? with _ | a
  · rfl
  have e : (fun j => a.transcript.past.length = 2 ∧ (veil C z).w.KeysDiffer (veilP C a) j) =
      fun j => a.transcript.past.length = 2 ∧ z.w.KeysDiffer a j := funext fun j => propext (and_congr_right' differ_veil)
  have e' (ap) : @Run.take (Bad.of z.fallen) G _ _ _ _ _ (veilP C a) z.w.tags ap r p = @Run.take (Bad.of z.fallen) G _ _ _ _ _ a z.w.tags ap r p := by
    unfold veilP; split_ifs <;> rfl
  have e'' : (veil C z).w.runs.length = z.w.runs.length := List.length_map _
  simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, e'', veilP_transcript, veilP_party]
  rw [e]
  exact congrArg (Option.bind · _) (e' _)
theorem names_veil : (veil C z).names c p = z.names c p := by
  simp only [Stand.names, veil_runs, veil_fallen]
  refine if_congr ?_ rfl rfl
  rcases z.w.runs[c]? with _ | a <;> simp
theorem streams_veil' (hi : i ∈ C ∨ a.party ∈ C) (e : a'.party = a.party) (e' : a'.transcript.sid = a.transcript.sid)
    (e'' : a'.own.1.named i = a.own.1.named i) : (ownAt F (veilW C w) a').streams i = (ownAt F w a).streams i := by
  simp only [World.own, e, e', e'']
  congr 2
  rcases a.transcript.sid with _ | I
  · rfl
  simp only [Option.bind_some, lookup_veil]
  rcases w.tables.lookup I with _ | T
  · rfl
  simp only [Option.map_some, Option.getD_some, veilT, merge, if_pos hi, if_pos hi.symm]
theorem own_veil (ha : a.party ∈ C) : ownAt F (veilW C w) a = ownAt F w a := by
  have e := funext fun i => streams_veil' (F := F) (w := w) (i := i) (.inr ha) rfl rfl rfl
  show PartyState.mk _ _ _ = PartyState.mk _ _ _
  congr 1
theorem streams_veil (hi : i ∈ C) (e : a'.party = a.party) (e' : a'.transcript.sid = a.transcript.sid) (e'' : a'.own.1.named = a.own.1.named) :
    (ownAt F (veilW C w) a').streams i = (ownAt F w a).streams i := streams_veil' (.inl hi) e e' (congrFun e'' i)

/-! ## The static state -/
theorem freeze_far (ha : a.party ∉ C) (hj : j ∉ C) : (w.freeze F C a).own.1.named j = a.own.1.named j :=
  if_neg fun e => e.2.elim hj ha
theorem Twin.party {b : PrepRun G} (h : Twin b a') : a'.party = b.party := by rw [h.same]
theorem Twin.transcript {b : PrepRun G} (h : Twin b a') : a'.transcript = b.transcript := by rw [h.same]
theorem Twin.own {b : PrepRun G} (h : Twin b a') : a'.own = b.own := by rw [h.same]
theorem Twin.log {b : PrepRun G} (h : Twin b a') : a'.log = b.log := by rw [h.same]
theorem Twin.result {b : PrepRun G} (h : Twin b a') : a'.result = b.result := by rw [h.same]
section
variable (N : Near C F w w' slots)
include N
theorem Near.get (hc : w.runs[c]? = some a) : ∃ a', w'.runs[c]? = some a' :=
  ⟨_, List.getElem?_eq_getElem (N.len ▸ (List.getElem?_eq_some_iff.1 hc).1)⟩
theorem Near.dummy (hc : w.runs[c]? = some a) (hc' : w'.runs[c]? = some a') (ha : a.party ∈ C) :
    a'.transcript.past = [] ∧ ¬ leads C a'.transcript.task a'.party := by
  have := N.runs c a hc a' hc'; rwa [if_pos ha] at this
theorem Near.twin (hc : w.runs[c]? = some a) (hc' : w'.runs[c]? = some a') (ha : a.party ∉ C) (hs : c ∉ slots) : Twin (w.freeze F C a) a' := by
  have := N.runs c a hc a' hc'; rwa [if_neg ha, if_neg hs] at this
theorem Near.early (hc : w.runs[c]? = some a) (hc' : w'.runs[c]? = some a') (ha : a.party ∉ C) (hs : c ∈ slots) : Early (w.freeze F C a) a' := by
  have := N.runs c a hc a' hc'; rwa [if_neg ha, if_pos hs] at this
/-- What holds of both kinds of static runs of parties outside C. -/
theorem Near.like (hc : w.runs[c]? = some a) (hc' : w'.runs[c]? = some a') (ha : a.party ∉ C) : a'.party = a.party ∧
    a'.transcript.task = a.transcript.task ∧ a'.transcript.sid = a.transcript.sid ∧ a'.own.1.named = (w.freeze F C a).own.1.named := by
  by_cases hs : c ∈ slots
  · have e := N.early hc hc' ha hs
    exact ⟨e.party.1, e.party.2.1, e.party.2.2, e.named⟩
  · have e := N.twin hc hc' ha hs
    exact ⟨e.party, congrArg (·.task) e.transcript, congrArg (·.sid) e.transcript, congrArg (·.1.named) e.own⟩
end
/-- A static run that holds what the frozen run holds has the values of the run. -/
theorem Near.own' (N : Near C F w w' slots) (s : F ⊆ C) (ha : a.party ∉ C) (rd : ∀ I ∈ a.transcript.sid, Read C w I) (past : a.transcript.past ≠ [])
    (e : a'.party = a.party) (e' : a'.transcript.sid = a.transcript.sid) (e'' : a'.own.1.named = (w.freeze F C a).own.1.named)
    (e2 : a'.own.1.received = a.own.1.received) (e3 : a'.own.2 = a.own.2) : ownAt C w' a' = ownAt F w a := by
  have key (i : Party G) : (ownAt C w' a').streams i = (ownAt F w a).streams i := by
    by_cases hi : i ∈ C
    · show (a'.own.1.named i).getD _ = _
      rw [e'', show (w.freeze F C a).own.1.named i = some ((ownAt F w a).streams i) from if_pos ⟨past, .inl hi⟩]; rfl
    simp only [World.own, corrupt_of, e, e', e'', freeze_far ha hi, if_neg hi, if_neg fun h => hi (s h)]
    congr 1
    rcases hI : a.transcript.sid with _ | I
    · rfl
    obtain ⟨T, hT, T', hT', m⟩ := N.read I (rd I hI)
    have u (x y : Party G) (hx : x ∉ C) (hy : y ∉ C) : T' x y = T x y := by
      rw [congrFun (congrFun m x) y, merge, if_neg (not_or.2 ⟨hx, hy⟩)]
    simp only [Option.bind_some, Option.mem_def.1 hT, Option.mem_def.1 hT', Option.getD_some, u _ _ ha hi, u _ _ hi ha]
  have e1 := funext key
  show PartyState.mk _ _ _ = PartyState.mk _ _ _
  congr 1
theorem Near.own (N : Near C F w w' slots) (s : F ⊆ C) (ha : a.party ∉ C) (rd : ∀ I ∈ a.transcript.sid, Read C w I) (past : a.transcript.past ≠ [])
    (e : a'.party = a.party) (e' : a'.transcript.sid = a.transcript.sid) (e'' : a'.own = (w.freeze F C a).own) : ownAt C w' a' = ownAt F w a :=
  N.own' s ha rd past e e' (by rw [e'']) (by rw [e'']; rfl) (by rw [e'']; rfl)
/-- The run of a party outside C in a session has one number in both games. -/
theorem Near.mate (N : Near C F w w' slots) (hj : j ∉ C) (d : Transcript G) : w.peerRun d j = none ∧ w'.peerRun d j = none ∨
    ∃ (c : ℕ) (a a' : PrepRun G), w.runs[c]? = some a ∧ w'.runs[c]? = some a' ∧ w.peerRun d j = some a ∧ w'.peerRun d j = some a' := by
  refine find_pair _ _ _ _ N.len fun c a a' hc hc' => ?_
  by_cases ha : a.party ∈ C
  · have e : a'.transcript.sid = none := by simp [Transcript.sid, (N.dummy hc hc' ha).1]
    have e' : a.party ≠ j := fun q => hj (q ▸ ha)
    simp [e, e']
  · obtain ⟨e1, -, e2, -⟩ := N.like hc hc' ha
    simp only [e1, e2]
theorem Near.differ (N : Near C F w w' slots) (hj : j ∉ C) (ha : a.party ∉ C) (e : a'.party = a.party) (e' : a'.transcript.sid = a.transcript.sid)
    (e'' : a'.own.1.named j = a.own.1.named j) : w'.KeysDiffer a' j ↔ w.KeysDiffer a j := by
  let _ := Bad.of F
  have m : w'.peerRun a'.transcript j = w'.peerRun a.transcript j := by simp only [World.peerRun, e']
  simp only [World.KeysDiffer, e, e'', m]
  refine or_congr_right ?_
  rcases N.mate hj a.transcript with ⟨u, v⟩ | ⟨c, b, b', hc, hc', u, v⟩
  · simp [u, v]
  · have hb : b.party ∉ C := (mate_spec u).2.1 ▸ hj
    simp [u, v, (N.like hc hc' hb).2.2.2, freeze_far hb ha]
theorem leads_out {t : Task G} (h : leads C t j) : j ∉ C := by
  have := Finset.mem_of_min h
  rw [corrupt_of] at this
  exact (mem_sdiff.1 this).2
theorem Near.led (N : Near C F w w' slots) (t : Task G) : led C w' t = led C w t := by
  refine countP_pair _ _ _ _ N.len fun c a a' hc hc' => ?_
  by_cases ha : a.party ∈ C
  · have e : ¬ leads C a.transcript.task a.party := fun h => leads_out h ha
    simp [e, (N.dummy hc hc' ha).2]
  · obtain ⟨e1, e2, -⟩ := N.like hc hc' ha
    simp only [e1, e2]
/-- A reply that a run outside C takes is taken in the static game, if no tag is spoiled there. -/
theorem Near.hears (N : Near C z.fallen z.w w' slots) (s : z.fallen ⊆ C) (hc : z.w.runs[c]? = some a) (ha : a.party ∉ C) (hs : c ∉ slots) {q}
    (h : hearsAt z c r p = some (.inr q)) {p' : Private G} (e : p'.received = p.received) (e' : p'.spoiled = ∅) :
    @World.hears (Bad.of C) G w' c r p' = some (.inr q) := by
  obtain ⟨a₀, hc₀, ht, hn⟩ := (@hears_inr (Bad.of z.fallen) G _ _ _ _ _).1 h
  obtain rfl : a₀ = a := Option.some.inj (hc₀.symm.trans hc)
  obtain ⟨k, u, m, hk, hl, cl, rfl⟩ := (@take_inr (Bad.of z.fallen) G _ _ _ _ _ _ _ _ _ _ _).1 ht
  obtain ⟨a', hc'⟩ := N.get hc
  have tw := N.twin hc hc' ha hs
  have e1 : a'.party = a₀.party := tw.party
  have e2 : a'.transcript = a₀.transcript := tw.transcript
  have e3 : a'.wait = some k := (tw.waits (by show a₀.wait.isSome; simp [hk])).trans hk
  have e4 : a'.log.head? = some (u, m) := (congrArg List.head? tw.log).trans hl
  refine (@hears_inr (Bad.of C) G _ _ _ _ _).2 ⟨a', hc', (@take_inr (Bad.of C) G _ _ _ _ _ _ _ _ _ _ _).2 ⟨k, u, m, e3, e4, ?_, by rw [e]⟩, ?_⟩
  · simp only [Run.Clears, corrupt_of, e, e', e1, e2] at cl ⊢
    refine ⟨cl.1, fun j hj => ⟨notMem_empty j, fun hC => ?_⟩⟩
    obtain ⟨t1, y, hy, t2⟩ := (cl.2 j hj).2 fun hF => hC (s hF)
    refine ⟨fun q => t1 ⟨q.1, (N.differ hC ha e1 (by rw [e2]) ?_).1 q.2⟩, y, ?_, t2⟩
    · rw [tw.own, freeze_far ha hC]
    · rw [N.tags]; exact List.mem_filter.2 ⟨hy, by simpa [t2.1] using hC⟩
  · rw [e1, e2, N.len]; exact hn
end MoulinHelped.Adaptive.Wrap
