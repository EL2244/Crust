import MoulinHelped.Adaptive.Proof.WrapLazy
/-! # A move does not read streams between parties outside C in a session that none of them has joined -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {P : SessionId G → Prop} {L : List (SessionId G × Table G)} {w : World G} {z : Stand G} {c : ℕ} {r : Broadcast G} {p : Private G}

abbrev withT (w : World G) (L : List (SessionId G × Table G)) : World G := { w with tables := L }
theorem frozen_like (h : Like C P w.tables L) (hP : ∀ I, Read C w I → P I) : (withT w L).frozen F C = withT (w.frozen F C) L := by
  have : ((withT w L).frozen F C).runs = (w.frozen F C).runs := by
    rw [frozen_runs, frozen_runs]
    refine List.map_congr_left fun a ha => ?_
    have e : @World.own (Bad.of F) G (withT w L) a = @World.own (Bad.of F) G w a := h.own_run hP ha
    simp only [World.freeze, e]
  exact congrArg (fun l => ({ w with runs := l, tables := L } : World G)) this
theorem read_frozen {I} (h : Read C (w.frozen F C) I) : Read C w I := by
  obtain ⟨a, ha, e⟩ := h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  exact ⟨b, hb, e⟩
theorem first_like (fine : K.Fine g C) (h : Like C P w.tables L) (hP : ∀ I, Read C w I → P I) (a κ) :
    K.first ((withT w L).frozen F C) a κ = K.first (w.frozen F C) a κ := by
  rw [frozen_like h hP]
  refine fine.first_congr _ _ _ _ _ rfl rfl fun j _ => ?_
  show ((w.frozen F C).peerRun a.transcript j).map _ = _
  rcases e : (w.frozen F C).peerRun a.transcript j with _ | b
  · rfl
  · exact congrArg some (Like.own_run (w := w.frozen F C) h (fun I k => hP I (read_frozen k)) (List.mem_of_find?_eq_some e))
theorem holds_like (h : Like C P w.tables L) (hP : ∀ I, Read C w I → P I) (d j) :
    @World.holds (Bad.of F) G (withT w L) d j = @World.holds (Bad.of F) G w d j := by
  show (w.peerRun d j).elim _ _ = (w.peerRun d j).elim _ _
  rcases e : w.peerRun d j with _ | b
  · rfl
  · exact h.own_run hP (List.mem_of_find?_eq_some e)
theorem spoils_like {z' : Stand G} {L'} (h : Like C P z'.w.tables L) (hP : ∀ I, Read C z'.w I → P I) :
    (tabled z L').Spoils (tabled z' L) ↔ z.Spoils z' := by
  refine and_congr_right' (exists_congr fun I => and_congr_right' (exists_congr fun a => and_congr_right' (and_congr_right' (and_congr_right' (not_congr ?_)))))
  exact @World.sound_congr G _ _ _ (Bad.of z'.fallen) _ fun j _ => holds_like h hP _ j
theorem read_set {b : PrepRun G} (hP : ∀ I, Read C w I → P I) (hb : b.party ∈ C ∨ ∀ I ∈ b.transcript.sid, P I) :
    ∀ I, Read C { w with runs := w.runs.set c b } I → P I := fun I ⟨x, hx, k, e⟩ => by
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  exacts [hP I ⟨x, hx, k, e⟩, (hb.resolve_left k) I e]

/-- A reply that goes on finds its streams drawn, and P holds there if its party lies outside C. -/
def Has (C F : Finset (Party G)) (P : SessionId G → Prop) (w : World G) (c : ℕ) (r : Broadcast G) (p : Private G) : Prop :=
  ∀ a ∈ w.runs[c]?, ∀ q, @World.hears (Bad.of F) G w c r p = some (.inr q) → ∀ I ∈ (took a r).transcript.sid,
    (w.tables.lookup I).isSome ∧ (a.party ∉ C → P I)
theorem settle_like (fine : K.Fine g C) (h : Like C P w.tables L) (hP : ∀ I, Read C w I → P I) {b : PrepRun G}
    (hb : b.party ∈ C ∨ ∀ I ∈ b.transcript.sid, P I) (q : PreCommit G (PrepResult G)) :
    @World.settle (Bad.of F) G _ _ (withT w L) (K.liveMode g C F) c b q =
      (fun y => (y.1, withT y.2 L)) <$> @World.settle (Bad.of F) G _ _ w (K.liveMode g C F) c b q := by
  let _ := Bad.of F
  cases q with
  | send s k =>
    have e : (withT w L).own b = w.own b := h.own hb
    rw [settle_fly, settle_fly, map_pure]
    simp only [World.flown, e]
  | fail => rw [settle_fail, settle_fail, map_pure]
  | ask x _ => exact x.elim
  | done κ =>
    rw [settle_done, settle_done]
    set b' : PrepRun G := { b with result := some κ }
    rcases hI : b'.transcript.sid with _ | I
    · rw [pass_none (h := hI), pass_none (h := hI), map_pure]
    · rw [pass_eq (h := hI), pass_eq (h := hI)]
      have own (v : List (SessionId G × (Party G → OutputShares))) : World.entryAt ⟨w.runs.set c b', w.tags, L, v⟩ I b' κ =
          World.entryAt ⟨w.runs.set c b', w.tags, w.tables, v⟩ I b' κ := by
        have e : World.own ⟨w.runs.set c b', w.tags, L, v⟩ b' = World.own ⟨w.runs.set c b', w.tags, w.tables, v⟩ b' :=
          Like.own (w := ⟨w.runs.set c b', w.tags, w.tables, v⟩) h hb
        simp only [World.entryAt, e]
      have first : (K.liveMode g C F).firstCommit ⟨w.runs.set c b', w.tags, L, w.committed⟩ b' κ =
          (K.liveMode g C F).firstCommit ⟨w.runs.set c b', w.tags, w.tables, w.committed⟩ b' κ := by
        funext s
        exact congrArg (fun f => (f s.2).map fun t => ((0 : Party G → OutputShares), s.1, t))
          (first_like (w := { w with runs := w.runs.set c b' }) fine h (read_set hP hb) b' κ)
      unfold World.firstAt
      dsimp only
      split_ifs
      · simp only [pure_bind, Functor.map_map, own]
      · simp only [bind_map_left, _root_.map_bind, Functor.map_map, own, first]
theorem reply_like (fine : K.Fine g C) (h : Like C P w.tables L) (hP : ∀ I, Read C w I → P I) (has : Has C F P w c r p) :
    @answer (Bad.of F) G _ _ Task.plan (K.liveMode g C F) (.reply c r p) (withT w L) =
      (fun y => (y.1, withT y.2 L)) <$> @answer (Bad.of F) G _ _ Task.plan (K.liveMode g C F) (.reply c r p) w := by
  let _ := Bad.of F
  rcases hh : w.hears c r p with _ | (x | q)
  · rw [answer_reply_none _ _ w hh, answer_reply_none _ _ (withT w L) hh, map_pure]
  · obtain ⟨a, ha⟩ := hears_inl hh
    rw [answer_reply_word _ _ w ha hh, answer_reply_word _ _ (withT w L) ha hh, map_pure]
  · obtain ⟨a, ha, -, -⟩ := hears_inr.1 hh
    rw [answer_reply _ _ w ha hh, answer_reply _ _ (withT w L) ha hh]
    have d (v : World G) (e : ∀ I, (w.tables.lookup I).isSome → (v.tables.lookup I).isSome) :
        v.drawn (K.liveMode g C F) ⟨a.transcript.task, r :: a.transcript.past⟩ = pure v := by
      unfold World.drawn
      split
      · rename_i I hI
        exact if_pos (e I (has a ha q hh I hI).1)
      · rfl
    rw [d w fun _ e => e, d (withT w L) fun I e => (h.lookup I).1.trans e, pure_bind, pure_bind, _root_.map_bind]
    refine congrArg₂ _ rfl (funext fun v => settle_like fine h hP ?_ q)
    exact Classical.byCases .inl fun k => .inr fun I hI => (has a ha q hh I hI).2 k

/-- The result of a move, with the streams L. -/
abbrev tab {x : Act G} (L : List (SessionId G × Table G)) (y : x.Reply × Stand G × τ) : x.Reply × Stand G × τ := (y.1, tabled y.2.1 L, y.2.2)
theorem through_like {x : Move G} {t : τ} (e : @answer (Bad.of z.fallen) G _ _ Task.plan (K.liveMode g C z.fallen) x (withT z.w L) =
      (fun y => (y.1, withT y.2 L)) <$> @answer (Bad.of z.fallen) G _ _ Task.plan (K.liveMode g C z.fallen) x z.w) :
    K.through g C x (tabled z L, t) = (K.through g C x (z, t)).map (tab (x := .move x) L) := by
  unfold Kit.through step
  rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
  erw [e]
  erw [StateT.run_map]
  exact PMF.map_comp ..
/-- The act draws no streams, and is no fall outside C. -/
def Primed (C : Finset (Party G)) (P : SessionId G → Prop) (z : Stand G) : Act G → Prop
  | .move (.reply c r p) => Has C z.fallen P z.w c r (z.names c p)
  | .fall j => z.May j → j ∈ C
  | _ => True
theorem history_like {j : Party G} (h : Like C P z.w.tables L) (hj : j ∈ C) : (tabled z L).history j = z.history j := by
  unfold Stand.history
  congr 1
  dsimp only
  generalize z.w.tables = L₀ at h
  induction h with
  | nil => rfl
  | @cons y y' _ _ e _ ih =>
    rw [List.filter_cons, List.filter_cons, e.1]
    split_ifs
    · rw [List.map_cons, List.map_cons, ih, e.1]
      congr 2
      funext i
      rw [e.2 j i (.inr (.inl hj)), e.2 i j (.inr (.inr hj))]
    · exact ih
theorem without_like {j : Party G} (h : Like C P z.w.tables L) (hP : ∀ I, Read C z.w I → P I) : (tabled z L).without j = tabled (z.without j) L := by
  have : ((tabled z L).without j).w.runs = (z.without j).w.runs := by
    rw [without_runs, without_runs]
    refine List.map_congr_left fun a ha => ?_
    have e : @World.own (Bad.of z.fallen) G (withT z.w L) a = @World.own (Bad.of z.fallen) G z.w a := h.own_run hP ha
    unfold Stand.leave
    erw [e]
  exact congrArg (fun l => ({ z.without j with w := { z.w with runs := l, tables := L } } : Stand G)) this
theorem host_like (fine : K.Fine g C) (h : Like C P z.w.tables L) (hP : ∀ I, Read C z.w I → P I) {x : Act G} (ok : Primed C P z x) (t : τ) :
    K.host g C x (tabled z L, t) = (K.host g C x (z, t)).map (tab L) := by
  let _ := Bad.of z.fallen
  match x with
  | .fall j =>
    refine Eq.trans ?_ (PMF.pure_map _ _).symm
    by_cases may : z.May j
    · refine congrArg PMF.pure ((if_pos may).trans ?_)
      rw [if_pos may, history_like h (ok may), without_like h hP]
    · exact congrArg PMF.pure ((if_neg may).trans (by rw [if_neg may]))
  | .move (.start j t') =>
    refine Eq.trans ?_ (PMF.pure_map _ _).symm
    by_cases b : Begins z j t'
    · exact congrArg PMF.pure ((if_pos b).trans (by rw [if_pos b]; rfl))
    · exact congrArg PMF.pure ((if_neg b).trans (by rw [if_neg b]))
  | .move (.online (.sign c ts msg)) => rw [Kit.host, Kit.host]; erw [PMF.map_comp]; rfl
  | .move (.reply c r p) => exact through_like (x := .reply c r (z.names c p)) (reply_like fine h hP ok)
  | .move .look => exact through_like (x := .look) (by rw [answer_look, answer_look, map_pure])
  | .move (.online (.ora o)) => exact through_like (x := .online (.ora o)) (by rw [answer_after, answer_after, Functor.map_map])
  | .move (.online (.next c r p)) => exact through_like (x := .online (.next c r p)) (by rw [answer_after, answer_after, Functor.map_map])
  | .move (.online .look) => exact through_like (x := .online .look) (by rw [answer_after, answer_after, Functor.map_map])
  | .move (.online (.peek c r)) => exact through_like (x := .online (.peek c r)) (by rw [answer_after, answer_after, Functor.map_map])
  | .move (.online (.fastSign c ts msg x)) =>
    have q : PMF.pure (Response.quiet, tabled z L, t) = (PMF.pure (Response.quiet, z, t)).map
      (fun y : Response G × Stand G × τ => (y.1, tabled y.2.1 L, y.2.2)) := by rw [PMF.pure_map]
    show K.brief g C true c ts msg x (tabled z L, t) = (K.brief g C true c ts msg x (z, t)).map fun y => (y.1, tabled y.2.1 L, y.2.2)
    unfold Kit.brief
    dsimp only
    rcases z.s.runs[c]? with _ | a
    · exact q
    rcases hr : a.result.join with _ | pool <;> simp only [Option.elim_some, hr]
    · exact q
    split_ifs
    · rw [PMF.map_comp]; rfl
    · exact q
  | .move (.online (.fastNext c r x)) =>
    have q : PMF.pure (Response.quiet, tabled z L, t) = (PMF.pure (Response.quiet, z, t)).map
      (fun y : Response G × Stand G × τ => (y.1, tabled y.2.1 L, y.2.2)) := by rw [PMF.pure_map]
    show K.onward g C true c r x (tabled z L, t) = (K.onward g C true c r x (z, t)).map fun y => (y.1, tabled y.2.1 L, y.2.2)
    unfold Kit.onward
    dsimp only
    rcases z.s.runs[c]? with _ | a
    · exact q
    rcases hr : z.s.fast.waits.lookup c with _ | k <;> simp only [Option.elim_some, hr]
    · exact q
    rw [PMF.map_comp]; rfl
  | .move (.abort c) =>
    refine through_like (x := .abort c) ?_
    rw [answer_stop, answer_stop, map_pure]
    show pure (match z.w.runs[c]? with | none => _ | some a => _) = _
    rcases ha : z.w.runs[c]? with _ | a
    · rfl
    · have e : (withT z.w L).own a = z.w.own a := h.own_run hP (List.mem_of_getElem? ha)
      simp only [e]
/-- A reply that draws the streams of its session. -/
theorem host_draws {a : PrepRun G} {q} {I : SessionId G} (ha : z.w.runs[c]? = some a) (hq : hearsAt z c r (z.names c p) = some (.inr q))
    (hI : (took a r).transcript.sid = some I) (hl : z.w.tables.lookup I = none) (t : τ) : K.host g C (.move (.reply c r p)) (z, t) =
      (unif (Table G)).bind fun T => K.host g C (.move (.reply c r p)) (tabled z ((I, T) :: z.w.tables), t) := by
  let _ := Bad.of z.fallen
  have hI' : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I := hI
  have e (T : Table G) := answer_reply Task.plan (K.liveMode g C z.fallen) (withT z.w ((I, T) :: z.w.tables)) ha hq
  have e' := answer_reply Task.plan (K.liveMode g C z.fallen) z.w ha hq
  simp only [World.drawn, hI', hl, List.lookup_cons_self, Option.isSome_none, Option.isSome_some, if_true, Bool.false_eq_true, if_false,
    pure_bind, bind_map_left] at e e'
  show K.through g C (.reply c r (z.names c p)) (z, t) = (unif (Table G)).bind fun T => K.through g C (.reply c r (z.names c p)) (tabled z ((I, T) :: z.w.tables), t)
  unfold Kit.through step
  erw [e']
  simp only [PMF.map_comp]
  refine Eq.trans (congrArg (PMF.map _) (PMF.bind_map _ _ _)) ((PMF.map_bind ..).trans (congrArg _ (funext fun T => ?_)))
  erw [e T]
  rfl
end MoulinHelped.Adaptive.Wrap
