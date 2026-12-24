import MoulinHelped.Adaptive.Proof.WrapPair
/-! # What the hosts over a kit keep -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {z : Stand G × τ} {c : ℕ} {r : Broadcast G} {p : Private G}

/-- The state with other streams. -/
abbrev tabled (z : Stand G) (L : List (SessionId G × Table G)) : Stand G := { z with w := { z.w with tables := L } }
theorem through_moves (x : Move G) : ∀ y ∈ (K.through g C x z).support,
    y.2.1.falls = z.1.falls ∧ y.2.1.opened = z.1.opened ∧ @Moves (Bad.of z.1.fallen) G Task.plan z.1.w x (y.1, y.2.1.w) := by
  intro y hy
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  exact ⟨rfl, rfl, @support_moves (Bad.of z.1.fallen) G Task.plan _ _ x _ v hv⟩
/-- A move of four rounds changes the state after the commit point, the streams for pads and the log of openings alone. -/
theorem brief_form (late c ts msg x) : ∀ y ∈ (K.brief g C late c ts msg x z).support,
    y.2.1.falls = z.1.falls ∧ y.2.1.w = z.1.w ∧ z.1.opened <+: y.2.1.opened := by
  intro y hy
  have quiet (h : y ∈ (PMF.pure (Response.quiet, z)).support) : y.2.1.falls = z.1.falls ∧ y.2.1.w = z.1.w ∧ z.1.opened <+: y.2.1.opened := by
    cases (PMF.mem_support_pure_iff _ _).1 h; exact ⟨rfl, rfl, List.prefix_rfl⟩
  unfold Kit.brief at hy
  rcases ha : z.1.s.runs[c]? with _ | a <;> rw [ha] at hy
  · exact quiet hy
  rcases hr : a.result.join with _ | pool <;> simp only [Option.elim_some, hr] at hy
  · exact quiet hy
  split_ifs at hy
  · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact ⟨rfl, rfl, List.prefix_append _ _⟩
  · exact quiet hy
theorem onward_form (late c r x) : ∀ y ∈ (K.onward g C late c r x z).support,
    y.2.1.falls = z.1.falls ∧ y.2.1.w = z.1.w ∧ z.1.opened <+: y.2.1.opened := by
  intro y hy
  have quiet (h : y ∈ (PMF.pure (Response.quiet, z)).support) : y.2.1.falls = z.1.falls ∧ y.2.1.w = z.1.w ∧ z.1.opened <+: y.2.1.opened := by
    cases (PMF.mem_support_pure_iff _ _).1 h; exact ⟨rfl, rfl, List.prefix_rfl⟩
  unfold Kit.onward at hy
  rcases ha : z.1.s.runs[c]? with _ | a <;> rw [ha] at hy
  · exact quiet hy
  rcases hr : z.1.s.fast.waits.lookup c with _ | k <;> simp only [Option.elim_some, hr] at hy
  · exact quiet hy
  obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  exact ⟨rfl, rfl, List.prefix_rfl⟩
theorem host_steps (x : Move G) : ∀ y ∈ (K.host g C (.move x) z).support, z.1.Steps y.2.1 ∧ z.1.opened <+: y.2.1.opened := by
  let _ := Bad.of z.1.fallen
  have plain (x : Move G) (h : ∀ c r p, x = .reply c r p → z.1.w.Plain c p) :
      ∀ y ∈ (K.through g C x z).support, z.1.Steps y.2.1 ∧ z.1.opened <+: y.2.1.opened := fun y hy =>
    have e := through_moves x y hy; ⟨⟨e.1, e.2.2.stepF h⟩, e.2.1 ▸ List.prefix_rfl⟩
  match x with
  | .start j t =>
    intro y hy
    cases (PMF.mem_support_pure_iff _ _).1 hy
    split_ifs with hs
    · exact ⟨⟨rfl, .begun hs.1 (by rw [corrupt_of]; exact hs.2.1) hs.2.2.1⟩, List.prefix_rfl⟩
    · exact ⟨⟨rfl, .same⟩, List.prefix_rfl⟩
  | .online (.sign c ts msg) =>
    intro y hy
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact ⟨⟨rfl, .same⟩, List.prefix_append _ _⟩
  | .reply c r p => exact plain (.reply c r (z.1.names c p)) fun _ _ _ e => by cases e; exact z.1.names_plain c p
  | .abort c => exact plain (.abort c) nofun
  | .look => exact plain .look nofun
  | .online (.ora x) => exact plain (.online (.ora x)) nofun
  | .online (.next c r p) => exact plain (.online (.next c r p)) nofun
  | .online .look => exact plain (.online .look) nofun
  | .online (.peek c r) => exact plain (.online (.peek c r)) nofun
  | .online (.fastSign c ts msg x) =>
    intro y hy
    have e := brief_form true c ts msg x y hy
    exact ⟨⟨e.1, e.2.1 ▸ .same⟩, e.2.2⟩
  | .online (.fastNext c r x) =>
    intro y hy
    have e := onward_form true c r x y hy
    exact ⟨⟨e.1, e.2.1 ▸ .same⟩, e.2.2⟩
theorem host_fall {j : Party G} {y} (hy : y ∈ (K.host g C (.fall j) z).support) :
    y = if z.1.May j then (some (z.1.history j), z.1.without j, z.2) else (none, z) :=
  (PMF.mem_support_pure_iff _ _).1 hy
theorem host_sane (fit : G.Fit) (x : Act G) {z : Stand G × τ} (h : z.1.Sane) : ∀ r ∈ (K.host g C x z).support, r.2.1.Sane := by
  intro y hy
  cases x with
  | move x => exact h.step fit (host_steps x y hy).1
  | fall j =>
    rw [host_fall hy]
    split_ifs with may
    exacts [h.without may, h]

/-! ## Other streams in a session that no party outside C has read -/
/-- The streams L differ from L₀ only between parties outside C, in sessions where P fails. -/
def Like (C : Finset (Party G)) (P : SessionId G → Prop) (L₀ L : List (SessionId G × Table G)) : Prop :=
  List.Forall₂ (fun y y' => y'.1 = y.1 ∧ ∀ a b, P y.1 ∨ a ∈ C ∨ b ∈ C → y'.2 a b = y.2 a b) L₀ L
section
variable {P : SessionId G → Prop} {L₀ L : List (SessionId G × Table G)}
theorem Like.keys (h : Like C P L₀ L) : L.map (·.1) = L₀.map (·.1) := by
  induction h with
  | nil => rfl
  | cons e _ ih => rw [List.map_cons, List.map_cons, e.1, ih]
theorem Like.lookup (h : Like C P L₀ L) (I : SessionId G) : (L.lookup I).isSome = (L₀.lookup I).isSome ∧
    ∀ a b, P I ∨ a ∈ C ∨ b ∈ C → (L.lookup I).getD 0 a b = (L₀.lookup I).getD 0 a b := by
  induction h with
  | nil => exact ⟨rfl, fun _ _ _ => rfl⟩
  | @cons y y' _ _ e _ ih =>
    obtain ⟨J, T⟩ := y; obtain ⟨J', T'⟩ := y'
    obtain ⟨rfl, e⟩ : J' = J ∧ _ := e
    by_cases hI : I = J'
    · subst hI; simp only [List.lookup_cons_self]; exact ⟨rfl, e⟩
    · have : (I == J') = false := beq_false_of_ne hI
      simp only [List.lookup_cons, this]; exact ih
theorem Like.own {w : World G} (h : Like C P w.tables L) {a : PrepRun G} (ha : a.party ∈ C ∨ ∀ I ∈ a.transcript.sid, P I) :
    ownAt F { w with tables := L } a = ownAt F w a := by
  unfold ownAt World.own
  dsimp only
  congr 1
  funext j
  rcases hI : a.transcript.sid with _ | I
  · rfl
  · have e (i k) (hk : i = a.party ∨ k = a.party) := (h.lookup I).2 i k (by
      rcases ha with ha | ha
      · rcases hk with rfl | rfl
        exacts [.inr (.inl ha), .inr (.inr ha)]
      · exact .inl (ha I hI))
    simp only [Option.bind_some, e a.party j (.inl rfl), e j a.party (.inr rfl)]
theorem Like.own_run {w : World G} (h : Like C P w.tables L) (hP : ∀ I, Read C w I → P I) {a : PrepRun G} (ha : a ∈ w.runs) :
    ownAt F { w with tables := L } a = ownAt F w a :=
  h.own (Classical.byCases .inl fun hC => .inr fun I hI => hP I ⟨a, ha, hC, hI⟩)
theorem Like.sane {z : Stand G} (h : Like C P z.w.tables L) (hP : ∀ I, Read C z.w I → P I) (hz : z.Sane) : (tabled z L).Sane := by
  let _ := Bad.of z.fallen
  have t := hz.tidy
  have k := h.keys
  refine ⟨⟨hz.nodup, hz.bears, ⟨fun c a hc => ?_, ⟨t.count.1, ?_⟩, k ▸ t.tables, k ▸ t.drawn, t.tags, t.passed⟩, hz.idle⟩, fun a ha y hy => ?_⟩
  · have f := t.runs c a hc
    refine ⟨f.task, f.gone, f.nonce, fun e => ⟨(f.mate e).1, ?_⟩, f.sent, f.wait, f.kept, f.length, f.tested, f.early⟩
    have := (f.mate e).2
    unfold World.index at this ⊢
    simpa only [List.map_reverse, k] using this
  · have := congrArg List.length k
    rw [List.length_map, List.length_map] at this
    exact this ▸ t.count.2
  · exact (hz.seen a ha y hy).trans (congrArg y.1.body (h.own_run (F := z.fallen) hP ha).symm)
end
theorem like_retable {w : World G} {I : SessionId G} {T : Table G} (T' : Table G) (nd : (w.tables.map (·.1)).Nodup) (hI : w.tables.lookup I = some T)
    {P : SessionId G → Prop} (hP : ¬ P I) : Like C P w.tables (retable w I (merge C T T')).tables := by
  rw [retable]
  simp only [hI, Option.isSome_some, if_true]
  rw [Like, List.forall₂_map_right_iff, List.forall₂_same]
  intro y hy
  split_ifs with e
  · have : w.tables.lookup y.1 = some y.2 := by
      clear hI e
      generalize w.tables = l at nd hy
      induction l with
      | nil => cases hy
      | cons x l ih =>
        rw [List.map_cons, List.nodup_cons] at nd
        rcases List.mem_cons.1 hy with rfl | hy'
        · exact List.lookup_cons_self
        · have : (y.1 == x.1) = false := beq_false_of_ne fun e => nd.1 (e ▸ List.mem_map_of_mem hy')
          obtain ⟨J, T⟩ := x
          simp only [List.lookup_cons, this]
          exact ih nd.2 hy'
    rw [e, hI] at this
    cases this
    refine ⟨e.symm, fun a b hab => if_pos (hab.resolve_left (e ▸ hP))⟩
  · exact ⟨rfl, fun _ _ _ => rfl⟩
/-- A draw ahead of the reply that would make it. -/
theorem moves_ahead [Bad] {w : World G} {a : PrepRun G} {q} {I : SessionId G} {T : Table G} {y} (ha : w.runs[c]? = some a)
    (h : w.hears c r p = some (.inr q)) (hI : (took a r).transcript.sid = some I) (hl : w.tables.lookup I = none)
    (m : Moves Task.plan { w with tables := (I, T) :: w.tables } (.reply c r p) y) : Moves Task.plan w (.reply c r p) y := by
  obtain ⟨μ, rfl⟩ := m
  refine ⟨{ μ with table := fun _ => T }, ?_⟩
  have hI' : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I := hI
  rw [answer_reply _ _ w ha h, answer_reply _ μ { w with tables := (I, T) :: w.tables } ha h]
  simp only [World.drawn, hI', hl, List.lookup_cons_self, Option.isSome_none, Option.isSome_some, if_true, Bool.false_eq_true, if_false]
  cases q <;> rfl
theorem fresh_mem {x : Act G} {z y : Stand G} (hy : y ∈ (fresh C x z).support) : y = z ∨ ∃ c r p I T T', x = .move (.reply c r p) ∧
    Opens C z c r p I ∧ (∀ T₀ ∈ z.w.tables.lookup I, T = T₀) ∧ y = { z with w := retable z.w I (merge C T T') } := by
  unfold fresh at hy
  split at hy
  · split_ifs at hy with h
    · obtain ⟨T, hT, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
      obtain ⟨T', -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
      refine .inr ⟨_, _, _, _, T, T', rfl, h.choose_spec, fun T₀ e => ?_, (PMF.mem_support_pure_iff _ _).1 hy⟩
      rw [Option.mem_def.1 e] at hT
      exact (PMF.mem_support_pure_iff _ _).1 hT
    · exact .inl ((PMF.mem_support_pure_iff _ _).1 hy)
  · exact .inl ((PMF.mem_support_pure_iff _ _).1 hy)
theorem lazy_sane (fit : G.Fit) (x : Act G) {z : Stand G × τ} (h : z.1.Sane) : ∀ r ∈ (K.lazy g C x z).support, r.2.1.Sane := by
  intro v hv
  obtain ⟨y, hy, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
  rcases fresh_mem hy with rfl | ⟨c, r, p, I, T, T', rfl, o, hT, rfl⟩
  · exact host_sane fit x h v hv
  obtain ⟨a, ha, -, ⟨q, hq⟩, hI, hr⟩ := o
  rcases hl : z.1.w.tables.lookup I with _ | T₀
  · let _ := Bad.of z.1.fallen
    have e := through_moves (z := ({ z.1 with w := retable z.1.w I (merge C T T') }, z.2)) (.reply c r (z.1.names c p)) v hv
    refine h.step fit ⟨e.1, Moves.stepF (x := .reply c r (z.1.names c p)) (y := (v.1, v.2.1.w)) (moves_ahead (T := merge C T T') ha hq hI hl ?_)
      fun _ _ _ e => by cases e; exact z.1.names_plain c p⟩
    have e' : retable z.1.w I (merge C T T') = { z.1.w with tables := (I, merge C T T') :: z.1.w.tables } := by
      simp only [retable, hl, Option.isSome_none, Bool.false_eq_true, if_false]
    exact e' ▸ e.2.2
  · cases hT T₀ hl
    refine host_sane fit _ ?_ v hv
    exact (like_retable (C := C) T' (@World.TidyF.tables G (Bad.of z.1.fallen) _ _ h.tidy) hl hr).sane (fun _ e => e) h

/-! ## Lost games stay lost -/
theorem fresh_keeps {x : Act G} {z y : Stand G} (hy : y ∈ (fresh C x z).support) : y = tabled z y.w.tables := by
  rcases fresh_mem hy with rfl | ⟨c, r, p, I, T, T', -, -, -, rfl⟩ <;> rfl
/-- The parties and tasks of the runs. -/
abbrev roles (w : World G) := w.runs.map fun a => (a.party, a.transcript.task)
theorem roles_set {w : World G} {a b : PrepRun G} (ha : w.runs[c]? = some a) (e : b.party = a.party) (e' : b.transcript.task = a.transcript.task) :
    (w.runs.set c b).map (fun a => (a.party, a.transcript.task)) = roles w := by
  rw [List.map_set, e, e']
  refine List.ext_getElem? fun n => ?_
  rw [List.getElem?_set]
  split_ifs with h h'
  · subst h; rw [List.getElem?_map, ha]; rfl
  · subst h; exact (List.getElem?_eq_none (Nat.le_of_not_lt h')).symm
  · rfl
theorem ge_prefix {α : Type} {l l' : List α} (h : l = l') : l' <+: l := h ▸ List.prefix_rfl
theorem roles_step [Bad] {w w' : World G} (s : w.StepF Task.plan w') : roles w <+: roles w' := by
  cases s with
  | same => exact List.prefix_rfl
  | begun => exact (List.prefix_append _ _).map _
  | @quiet c a ha => exact ge_prefix (roles_set (b := { a with wait := none }) ha rfl rfl)
  | @reply μ c r p _ =>
    rcases hh : w.hears c r p with _ | (x | q)
    · rw [answer_reply_none _ μ w hh]; exact List.prefix_rfl
    · obtain ⟨a, ha⟩ := hears_inl hh
      rw [answer_reply_word _ μ w ha hh]
      exact ge_prefix (roles_set (b := { a with wait := none }) ha rfl rfl)
    · obtain ⟨a, ha, -, -⟩ := hears_inr.1 hh
      rw [answer_reply_id μ ha hh]
      have e : (w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩).runs = w.runs := by
        unfold World.drawn; split
        · split_ifs <;> rfl
        · rfl
      unfold roles
      rw [(settle_form μ q).1, e, roles_set ha (by cases q <;> rfl) (by cases q <;> rfl)]
theorem led_eq (w : World G) (t : Task G) : led C w t = (roles w).countP fun y => leads C y.2 y.1 ∧ y.2.cap.1 = t.cap.1 := by
  rw [led, List.countP_map]; rfl
theorem capped_back {z z' : Stand G} (h : roles z.w <+: roles z'.w) (h' : z.opened <+: z'.opened) (k : CappedAt C z') : CappedAt C z := by
  refine ⟨fun t => le_trans ?_ (k.1 t), le_trans ?_ k.2⟩
  · rw [led_eq, led_eq]; exact h.sublist.countP_le
  · obtain ⟨l, e⟩ := h'
    rw [← e, spent, spent, List.filter_append, List.map_append, List.sum_append]
    exact Nat.le_add_right _ _
theorem host_grows (x : Act G) : ∀ y ∈ (K.host g C x z).support,
    z.1.fallen ⊆ y.2.1.fallen ∧ roles z.1.w <+: roles y.2.1.w ∧ z.1.opened <+: y.2.1.opened := by
  intro y hy
  cases x with
  | move x =>
    have e := host_steps x y hy
    exact ⟨(congrArg List.toFinset e.1.1).ge, @roles_step G (Bad.of z.1.fallen) _ _ e.1.2, e.2⟩
  | fall j =>
    rw [host_fall hy]
    split_ifs
    · refine ⟨by rw [Stand.fallen_without]; exact subset_insert _ _, ?_, List.prefix_rfl⟩
      unfold roles
      rw [without_runs, List.map_map]
      exact List.prefix_rfl
    · exact ⟨subset_rfl, List.prefix_rfl, List.prefix_rfl⟩
theorem lazy_grows (x : Act G) : ∀ y ∈ (K.lazy g C x z).support,
    z.1.fallen ⊆ y.2.1.fallen ∧ roles z.1.w <+: roles y.2.1.w ∧ z.1.opened <+: y.2.1.opened := by
  intro v hv
  obtain ⟨y, hy, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
  rw [fresh_keeps hy] at hv
  exact host_grows (z := (tabled z.1 y.w.tables, z.2)) x v hv
theorem dead_stays (x : Act G) {z : (Stand G × τ) × Bool} (h : Dead C z) : ∀ r ∈ (flagged (K.lazy g C) x z).support, Dead C r.2 := by
  intro v hv
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
  have e := lazy_grows x y hy
  rcases h with h | h | h
  · exact .inl (by simp only [h, Bool.true_or])
  · exact .inr (.inl fun s => h (e.1.trans s))
  · exact .inr (.inr fun k => h (capped_back e.2.1 e.2.2 k))
theorem reply_keeps [Bad] {m : Type → Type} [Monad m] [LawfulMonad m] (η : Hooks G m) (add : Entry G → m (Entry G)) (x : OnlineMove G) (h : Held G) :
    reply η add x h = (fun r => (r.1, { r.2 with buf := h.buf, lost := h.lost })) <$> reply η add x h := by
  cases x with
  | ora z => simp only [reply, Functor.map_map]
  | look => simp only [reply, Functor.map_map]
  | peek c r => simp only [reply, Functor.map_map]
  | fastSign c ts msg x => simp only [reply, Functor.map_map]
  | fastNext c r x => simp only [reply, Functor.map_map]
  | next c r p =>
    simp only [reply, shadow]
    split_ifs
    · simp only [Functor.map_map]
    · simp only [Option.elim, map_pure]
    · rcases h.buf[c / 4]? with _ | e <;> simp only [Option.elim, map_pure, _root_.map_bind]
    · rcases h.buf[(c / 4).unpair.1]? with _ | e
      · simp only [Option.elim, map_pure]
      · dsimp only [Option.elim]
        split <;> simp only [map_pure, Functor.map_map]
    · rcases h.ghosts[c / 4]? with _ | e <;> simp only [Option.elim, map_pure, Functor.map_map]
  | sign c ts msg =>
    simp only [reply, shadow]
    split_ifs
    · simp only [Functor.map_map]
    · rcases h.ghosts[c / 2]? with _ | e <;> simp only [Option.elim, map_pure, Functor.map_map]
theorem held_after (x : OnlineMove G) (y : Held G × τ) : ∀ v ∈ ((K.held g C).after x y).support, v.2.1.buf = y.1.buf ∧ v.2.1.lost = y.1.lost := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
  rw [@reply_keeps G (Bad.of C)] at hu
  obtain ⟨u', -, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
  cases (PMF.mem_support_pure_iff _ _).1 e
  exact ⟨rfl, rfl⟩
/-- The computation keeps the property P of the state. -/
def Stays {σ α : Type} (P : σ → Prop) (x : StateT σ PMF α) : Prop := ∀ s, P s → ∀ r ∈ (x s).support, P r.2
section
variable {σ α β : Type} {P : σ → Prop}
theorem Stays.pure (a : α) : Stays P (pure a : StateT σ PMF α) := fun s h r hr => by
  cases (PMF.mem_support_pure_iff _ _).1 hr; exact h
theorem Stays.bind {x : StateT σ PMF α} {f : α → StateT σ PMF β} (h : Stays P x) (hf : ∀ a, Stays P (f a)) : Stays P (x >>= f) := fun s hs r hr => by
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  exact hf y.1 y.2 (h s hs y hy) r hr
theorem Stays.map {x : StateT σ PMF α} (f : α → β) (h : Stays P x) : Stays P (f <$> x) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ => .pure _
theorem stays_answer [Bad] {μ : Mode G (StateT σ PMF)} (h1 : ∀ w, Stays P (μ.table w)) (h2 : ∀ w a, Stays P (μ.dither w a))
    (h3 : ∀ t j, Stays P (μ.takes t j)) (h4 : ∀ w a κ, Stays P (μ.firstCommit w a κ)) (h5 : ∀ e, Stays P (μ.enter e))
    (h6 : ∀ x, Stays P (μ.online x)) (x : Move G) (w : World G) : Stays P (answer Task.plan μ x w) := by
  cases x with
  | start j t => rw [answer_start]; exact (h3 t j).bind fun _ => .pure _
  | abort c => rw [answer_stop]; exact .pure _
  | look => exact .pure _
  | online x => rw [answer_after]; exact (h6 x).map _
  | reply c r p =>
    rcases hh : w.hears c r p with _ | (x | q)
    · rw [answer_reply_none _ μ w hh]; exact .pure _
    · obtain ⟨a, ha⟩ := hears_inl hh
      rw [answer_reply_word _ μ w ha hh]; exact .pure _
    · obtain ⟨a, ha, -, -⟩ := hears_inr.1 hh
      rw [answer_reply _ μ w ha hh]
      refine Stays.bind ?_ fun W => Stays.bind ?_ fun v => ?_
      · unfold World.drawn
        split
        · split_ifs
          exacts [.pure _, (h1 w).map _]
        · exact .pure _
      · split_ifs
        exacts [h2 _ _, .pure _]
      · cases q with
        | send s k => exact .pure _
        | fail => exact .pure _
        | ask x _ => exact x.elim
        | done κ =>
          rw [settle_done]
          rcases hI : ({ heard a r p v with result := some κ } : PrepRun G).transcript.sid with _ | I
          · rw [pass_none (h := hI)]; exact .pure _
          · rw [pass_eq (h := hI)]
            refine Stays.bind ?_ fun _ => (h5 _).map _
            unfold World.firstAt
            split_ifs
            exacts [.pure _, (h4 _ _ _).map _]
theorem stays_pick (p : PMF α) : Stays P fun s => p.map (·, s) := fun s h r hr => by
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact h
end
theorem lost_stays (x : Move G) {y : World G × Held G × τ} (h : y.2.1.lost = true) : ∀ r ∈ (K.static g C x y).support, r.2.2.1.lost = true := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
  refine @stays_answer G (Held G × τ) (·.1.lost = true) (Bad.of C) (K.heldMode g C) (fun _ => stays_pick _) (fun _ _ => stays_pick _)
    (fun _ _ s h r hr => ?_) (fun w a κ s h r hr => ?_) (fun _ s h r hr => ?_) (fun x s h r hr => ?_) x y.1 y.2 h u hu
  · cases (PMF.mem_support_pure_iff _ _).1 hr; exact h
  · simp only [Kit.heldMode] at hr
    split_ifs at hr
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact h
    · cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
  · cases (PMF.mem_support_pure_iff _ _).1 hr; exact h
  · exact (held_after x s r hr).2.trans h
end MoulinHelped.Adaptive.Wrap
