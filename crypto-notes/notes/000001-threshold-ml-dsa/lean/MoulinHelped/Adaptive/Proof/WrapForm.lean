import MoulinHelped.Adaptive.Proof.WrapPair
/-! # Closed forms of a reply in the two games -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {w : World G} {a : PrepRun G} {c : ℕ} {r : Broadcast G} {p : Private G}

/-- The streams of a new session, as a distribution. -/
def drawP (w : World G) (d : Transcript G) : PMF (World G) := d.sid.elim (PMF.pure w) fun I =>
  if (w.tables.lookup I).isSome then PMF.pure w else (unif (Table G)).map fun T => { w with tables := (I, T) :: w.tables }
/-- The dithers of a run, as a distribution. -/
def dithP (a : PrepRun G) : PMF (ℕ → Common.Pair) :=
  if Draws a then (each 64 fun _ => dither a.transcript.task.roundingRow).map nth else PMF.pure a.own.2

section
variable [Bad] {U : Above G} {μ : Mode G (Laws U)} {s : U.σ}
theorem step_none (h : w.hears c r p = none) : step Task.plan μ (.reply c r p) (w, s) = PMF.pure (.quiet, w, s) := by
  rw [step, answer_reply_none _ _ _ h]; exact PMF.pure_map _ _
theorem step_word {x} (ha : w.runs[c]? = some a) (h : w.hears c r p = some (.inl x)) :
    step Task.plan μ (.reply c r p) (w, s) = PMF.pure (x, { w with runs := w.runs.set c { a with wait := none } }, s) := by
  rw [step, answer_reply_word _ _ _ ha h]; exact PMF.pure_map _ _
theorem step_go (ht : ∀ w, μ.table w = U.pick (unif _))
    (hd : ∀ w a, μ.dither w a = U.pick (nth <$> each 64 fun _ => dither a.transcript.task.roundingRow)) {q}
    (ha : w.runs[c]? = some a) (h : w.hears c r p = some (.inr q)) :
    step Task.plan μ (.reply c r p) (w, s) = (drawP w (took a r).transcript).bind fun w₁ => (dithP a).bind fun v =>
      (w₁.settle μ c (heard a r p v) q s).map fun y => (y.1.1, y.1.2, y.2) := by
  rw [step, answer_reply _ _ _ ha h]
  have e1 : w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩ s = (drawP w (took a r).transcript).map (·, s) := by
    unfold World.drawn drawP
    show _ = PMF.map _ (Option.elim (Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩) _ _)
    rcases Transcript.sid (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G) with _ | I
    · exact (PMF.pure_map (·, s) w).symm
    · simp only [Option.elim]
      split_ifs
      · exact (PMF.pure_map (·, s) w).symm
      · rw [ht, PMF.map_comp]
        show ((unif (Table G)).map (·, s)).bind _ = _
        rw [PMF.bind_map]; rfl
  have e2 (w₁ : World G) : (if Draws a then μ.dither w₁ (took a r) else pure a.own.2) s = (dithP a).map (·, s) := by
    unfold dithP
    split_ifs
    · rw [hd]; rfl
    · exact (PMF.pure_map (·, s) _).symm
  show PMF.map _ ((w.drawn μ _ s).bind fun y => ((if Draws a then μ.dither y.1 (took a r) else pure a.own.2) y.2).bind fun v =>
    y.1.settle μ c (heard a r p v.1) q v.2) = _
  rw [e1, PMF.bind_map, PMF.map_bind]
  congr 1; funext w₁
  simp only [Function.comp]
  rw [e2, PMF.bind_map, PMF.map_bind]; rfl
end

section
variable {z : Stand G × τ}
theorem through_none (h : hearsAt z.1 c r p = none) : K.through g C (.reply c r p) z = PMF.pure (.quiet, z) := by
  exact (congrArg (PMF.map _) (@step_none G _ _ _ _ (Bad.of z.1.fallen) _ _ _ h)).trans (PMF.pure_map _ _)
theorem through_word {x} (ha : z.1.w.runs[c]? = some a) (h : hearsAt z.1 c r p = some (.inl x)) : K.through g C (.reply c r p) z =
    PMF.pure (x, { z.1 with w := { z.1.w with runs := z.1.w.runs.set c { a with wait := none } } }, z.2) := by
  exact (congrArg (PMF.map _) (@step_word G _ _ _ _ _ (Bad.of z.1.fallen) _ _ _ _ ha h)).trans (PMF.pure_map _ _)
theorem through_go {q} (ha : z.1.w.runs[c]? = some a) (h : hearsAt z.1 c r p = some (.inr q)) : K.through g C (.reply c r p) z =
    (drawP z.1.w (took a r).transcript).bind fun w₁ => (dithP a).bind fun v =>
      (@World.settle (Bad.of z.1.fallen) G _ _ w₁ (K.liveMode g C z.1.fallen) c (@heard (Bad.of z.1.fallen) G a r p v) q (z.1.s, z.2)).map
        fun y => (y.1.1, { z.1 with w := y.1.2, s := y.2.1 }, y.2.2) := by
  refine (congrArg (PMF.map _) (@step_go G _ _ _ _ _ (Bad.of z.1.fallen) _ _ _ (fun _ => rfl) (fun _ _ => rfl) _ ha h)).trans ?_
  refine (PMF.map_bind ..).trans (congrArg _ (funext fun w₁ => (PMF.map_bind ..).trans (congrArg _ (funext fun v => ?_))))
  exact PMF.map_comp ..
end
section
variable {s : Held G × τ}
theorem static_none (h : @World.hears (Bad.of C) G w c r p = none) : K.static g C (.reply c r p) (w, s) = PMF.pure (.quiet, w, s) :=
  @step_none G _ _ _ _ (Bad.of C) _ _ _ h
theorem static_go {q} (ha : w.runs[c]? = some a) (h : @World.hears (Bad.of C) G w c r p = some (.inr q)) : K.static g C (.reply c r p) (w, s) =
    (drawP w (took a r).transcript).bind fun w₁ => (dithP a).bind fun v =>
      (@World.settle (Bad.of C) G _ _ w₁ (K.heldMode g C) c (@heard (Bad.of C) G a r p v) q s).map fun y => (y.1.1, y.1.2, y.2) :=
  @step_go G _ _ _ _ _ (Bad.of C) _ _ _ (fun _ => rfl) (fun _ _ => rfl) _ ha h
end
theorem drawP_old {d : Transcript G} {I} (hI : d.sid = some I) (h : (w.tables.lookup I).isSome) : drawP w d = PMF.pure w := by
  rw [drawP, hI]; exact if_pos h
theorem drawP_new {d : Transcript G} {I} (hI : d.sid = some I) (h : w.tables.lookup I = none) :
    drawP w d = (unif (Table G)).map fun T => { w with tables := (I, T) :: w.tables } := by
  rw [drawP, hI]; exact if_neg (by simp [h])
theorem dithP_not (h : ¬ Draws a) : dithP a = PMF.pure a.own.2 := if_neg h
/-- A pass in the game with falls. -/
theorem live_commit {κ I} {s : State G} {t : τ} (hI : a.transcript.sid = some I) :
    @World.commit (Bad.of F) G _ _ w (K.liveMode g C F) a κ (s, t) =
      (if (w.committed.lookup I).isSome then PMF.pure (w, t) else
        (K.first (w.frozen F C) a κ t).map fun t' => ({ w with committed := w.committed ++ [(I, 0)] }, t')).bind fun y =>
      ((K.live g C F).enter (@World.entryAt (Bad.of F) G y.1 I a κ) (s, y.2)).map fun x => ((x.1, y.1), x.2) := by
  letI := Bad.of F
  rw [pass_eq _ _ hI, World.firstAt]
  split_ifs
  · rw [pure_bind, PMF.pure_bind]; rfl
  · show (((K.first (w.frozen F C) a κ t).map fun t => ((0 : Party G → OutputShares), s, t)).bind _).bind _ = _
    refine (congrArg (PMF.bind · _) (PMF.bind_map ..)).trans ((PMF.bind_bind ..).trans (Eq.trans ?_ (PMF.bind_map ..).symm))
    exact congrArg _ (funext fun t' => PMF.pure_bind _ _)
/-- A pass in the static game. -/
theorem held_commit {κ I} {h : Held G} {t : τ} (hI : a.transcript.sid = some I) :
    @World.commit (Bad.of C) G _ _ w (K.heldMode g C) a κ (h, t) = let w' := { w with committed := w.committed ++ [(I, 0)] }
      if (w.committed.lookup I).isSome then
        PMF.pure ((.quiet, w), { h with buf := h.buf ++ [(@World.entryAt (Bad.of C) G w I a κ).trim] }, t)
      else if soundAt C w a.transcript then (K.first w a κ t).map fun t' =>
        ((.quiet, w'), { h with buf := h.buf ++ [(@World.entryAt (Bad.of C) G w' I a κ).trim] }, t')
      else PMF.pure ((.quiet, w'), { h with buf := h.buf ++ [(@World.entryAt (Bad.of C) G w' I a κ).trim], lost := true }, t) := by
  letI := Bad.of C
  rw [pass_eq _ _ hI, World.firstAt]
  dsimp only
  split_ifs with h1 h2
  · rw [pure_bind]; exact PMF.pure_bind _ _
  · show (((if ¬ soundAt C w a.transcript then _ else _ : PMF _)).bind _).bind _ = _
    rw [if_neg (not_not.2 h2), PMF.bind_map, PMF.bind_bind]
    congr 1; funext t'
    exact (PMF.pure_bind _ _).trans (PMF.pure_bind _ _)
  · show (((if ¬ soundAt C w a.transcript then _ else _ : PMF _)).bind _).bind _ = _
    rw [if_pos h2]
    exact (congrArg (PMF.bind · _) (PMF.pure_bind _ _)).trans ((PMF.pure_bind _ _).trans (PMF.pure_bind _ _))
/-- No draw comes before a reply that opens no session. -/
theorem lazy_plain {z : Stand G × τ} (h : ∀ I, ¬ Opens C z.1 c r p I) :
    K.lazy g C (.move (.reply c r p)) z = K.through g C (.reply c r (z.1.names c p)) z := by
  rw [Kit.lazy, fresh, dif_neg (fun ⟨I, e⟩ => h I e)]; exact PMF.pure_bind _ _
section
variable {σ α β : Type} {h : (x : Move G) → σ → PMF (x.Reply × σ)} {s : σ}
theorem law_draws (d : Transcript G) : lawWith h (draws C w d) s = (drawP w d).map fun w₁ =>
    ({ w with tables := if w₁.tables.length = w.tables.length then w.tables else w₁.tables.modifyHead fun y => (y.1, veilT C y.2) }, s) := by
  unfold draws drawP
  rcases d.sid with _ | I
  · simp only [Option.elim, PMF.pure_map, if_true]; rfl
  · simp only [Option.elim]
    split_ifs
    · simp only [PMF.pure_map, if_true]; rfl
    · rw [lawWith_map, PMF.map_comp]
      show ((unif (Table G)).map (·, s)).map _ = _
      rw [PMF.map_comp]
      congr 1; funext T
      simp
theorem law_draws_old {d : Transcript G} {I} (hI : d.sid = some I) (e : (w.tables.lookup I).isSome) : draws C w d = pure w := by
  rw [draws, hI]; exact if_pos e
end
end MoulinHelped.Adaptive.Wrap
