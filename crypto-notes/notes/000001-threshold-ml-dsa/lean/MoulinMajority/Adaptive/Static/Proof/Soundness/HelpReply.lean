-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.HelpReply`.
import MoulinMajority.Adaptive.Static.Proof.Soundness.FamFacts
import MoulinMajority.Adaptive.Static.Proof.Soundness.FamPlan
import MoulinMajority.Adaptive.Static.Proof.Soundness.StayWalk
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Moulin.Proof
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {aim : Aim G} {I : SessionId G} {v : ℕ} {X : Type} [AddCommGroup X]
  {D : X → Table G}

theorem Stop.host_hears_none {w : World G} {s : U.σ} {c : ℕ} {r : Broadcast G} {p : Private G} (h : w.hears c r p = none) :
    Stop.host ρ U aim (.reply c r p) (w, s) = PMF.pure (.quiet, w, s) := by
  simp only [Stop.host, step, answer_reply_none ρ _ w h, StateT.run_pure]
  show PMF.map _ (PMF.pure _) = _
  rw [PMF.pure_map]
theorem Stop.reply_none_help {N : ℕ} (w : World G) (s : U.σ) (c : ℕ) (r : Broadcast G) (p : Private G)
    (hw : Stop.InFamily ρ I v D w) (hc : w.runs[c]? = none) : Stop.StepOk ρ aim I v D N w s (.reply c r p) := by
  have h0 : w.hears c r p = none := by simp [World.hears, hc]
  have h1 : ∀ δ, (w.bump I (D δ)).hears c r p = none := fun δ => by
    simp [World.hears, World.bump, hc]
  refine .inl ⟨fun δ => ?_, fun r' hr' a => ?_⟩
  · rw [Stop.host_hears_none (h1 δ), Stop.host_hears_none h0, PMF.pure_map]
  · rw [Stop.host_hears_none h0, PMF.support_pure, Set.mem_singleton_iff] at hr'
    subst hr'
    exact hw.2.2.2 a

variable {Dt : Table G}
theorem Stop.hears_bump (w : World G) (c : ℕ) (r : Broadcast G) (p : Private G) :
    (w.bump I Dt).hears c r p = w.hears c r p := rfl
theorem Stop.points_bump {w : World G} {d : Transcript G} (h : d.sid ≠ some I) : (w.bump I Dt).points ρ d = w.points ρ d := by
  funext b j
  simp only [World.points, World.holds]
  rcases e : w.peerRun d j with _ | m
  · have e' : (w.bump I Dt).peerRun d j = none := e
    rw [e']
    rfl
  · have e' : (w.bump I Dt).peerRun d j = some m := e
    rw [e']
    simp only [Option.elim]
    rw [Stop.own_bump_ne w Dt (fun hm => h ((mate_spec e).2.2.2 ▸ hm))]
theorem Stop.pointsK_bump {w : World G} {d : Transcript G} (h : d.sid ≠ some I) : (w.bump I Dt).pointsK d = w.pointsK d := by
  funext b j
  simp only [World.pointsK, World.holds]
  rcases e : w.peerRun d j with _ | m
  · have e' : (w.bump I Dt).peerRun d j = none := e
    rw [e']
    rfl
  · have e' : (w.bump I Dt).peerRun d j = some m := e
    rw [e']
    simp only [Option.elim]
    rw [Stop.own_bump_ne w Dt (fun hm => h ((mate_spec e).2.2.2 ▸ hm))]
theorem Stop.sound_bump {w : World G} {d : Transcript G} (h : d.sid ≠ some I) :
    (w.bump I Dt).Sound ρ d ↔ w.Sound ρ d := by
  simp only [World.Sound, World.dealt, Stop.points_bump h, Stop.pointsK_bump h]
theorem Stop.flown_bump {w : World G} {c : ℕ} {a : PrepRun G} (h : a.transcript.sid ≠ some I) (s : Outgoing G (PartyState G))
    (k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) :
    (w.bump I Dt).flown c a s k = (w.flown c a s k).bump I Dt := by
  rw [World.flown, World.flown, Stop.own_bump_ne w Dt h]
  rfl

theorem Stop.entryAt_bump {w : World G} {J : SessionId G} {a : PrepRun G} (h : a.transcript.sid ≠ some I) (κ : PrepResult G) :
    (w.bump I Dt).entryAt J a κ = w.entryAt J a κ := by
  simp only [World.entryAt, Stop.own_bump_ne w Dt h]
  rfl
theorem Stop.first_bump {w : World G} {a : PrepRun G} (h : a.transcript.sid ≠ some I) (κ : PrepResult G) :
    (mode' ρ U true aim 0).firstCommit (w.bump I Dt) a κ = (mode' ρ U true aim 0).firstCommit w a κ := by
  simp only [mode', Stop.sound_bump h, true_and, not_lt_zero, and_false, exists_false, if_false]
theorem Stop.firstAt_bump {w : World G} {J : SessionId G} {a : PrepRun G} (h : a.transcript.sid ≠ some I) (κ : PrepResult G) :
    (w.bump I Dt).firstAt (mode' ρ U true aim 0) J a κ =
      (fun w' : World G => w'.bump I Dt) <$> w.firstAt (mode' ρ U true aim 0) J a κ := by
  have hp : (w.bump I Dt).committed = w.committed := rfl
  simp only [World.firstAt, hp, Stop.first_bump h]
  split_ifs
  · rw [map_pure]
  · rw [Functor.map_map]; rfl
theorem Stop.pass_bump {w : World G} {a : PrepRun G} (h : a.transcript.sid ≠ some I) (κ : PrepResult G) :
    (w.bump I Dt).commit (mode' ρ U true aim 0) a κ =
      (fun y : Response G × World G => (y.1, y.2.bump I Dt)) <$> w.commit (mode' ρ U true aim 0) a κ := by
  rcases e : a.transcript.sid with _ | J
  · rw [pass_none _ _ e, pass_none _ _ e, map_pure]
  · rw [pass_eq _ _ e, pass_eq _ _ e, Stop.firstAt_bump h, map_bind, bind_map_left]
    congr 1
    funext w'
    rw [Stop.entryAt_bump h, Functor.map_map]
theorem Stop.settle_bump {w : World G} {c : ℕ} {a : PrepRun G} (h : a.transcript.sid ≠ some I) (p : PreCommit G (PrepResult G)) :
    (w.bump I Dt).settle (mode' ρ U true aim 0) c a p =
      (fun y : Response G × World G => (y.1, y.2.bump I Dt)) <$> w.settle (mode' ρ U true aim 0) c a p := by
  cases p with
  | send s k => rw [settle_fly, settle_fly, Stop.own_bump_ne w Dt h, Stop.flown_bump h, map_pure]
  | fail => rw [settle_fail, settle_fail, map_pure]; rfl
  | done κ =>
    rw [settle_done, settle_done]
    have e : ({ w.bump I Dt with runs := (w.bump I Dt).runs.set c { a with result := some κ } } : World G) =
        ({ w with runs := w.runs.set c { a with result := some κ } } : World G).bump I Dt := rfl
    rw [e]
    exact Stop.pass_bump (a := { a with result := some κ }) h κ
  | ask x k => exact x.elim

theorem Stop.drawn_bump {w : World G} {d : Transcript G} (hd : d.sid ≠ some I) :
    World.drawn (mode' ρ U true aim 0) (w.bump I Dt) d =
      (fun w' : World G => w'.bump I Dt) <$> World.drawn (mode' ρ U true aim 0) w d := by
  unfold World.drawn
  rcases e : d.sid with _ | J
  · rw [map_pure]
  · have hJ : J ≠ I := fun h' => hd (e.trans (congrArg some h'))
    have hl : (w.bump I Dt).tables.lookup J = w.tables.lookup J := Stop.lookup_map_ne Dt hJ w.tables
    simp only [hl]
    split_ifs
    · rw [map_pure]
    · rw [Functor.map_map]
      congr 1
      funext T
      simp only [World.bump, List.map_cons, if_neg hJ]
theorem Stop.answer_bump {w : World G} {c : ℕ} {r : Broadcast G} {p : Private G} {a : PrepRun G} (hc : w.runs[c]? = some a)
    (hd : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid ≠ some I) :
    answer ρ (mode' ρ U true aim 0) (.reply c r p) (w.bump I Dt) =
      (fun y : Response G × World G => (y.1, y.2.bump I Dt)) <$> answer ρ (mode' ρ U true aim 0) (.reply c r p) w := by
  have hc' : (w.bump I Dt).runs[c]? = some a := hc
  rcases hh : w.hears c r p with _ | (x | kk)
  · rw [answer_reply_none ρ _ (w.bump I Dt) ((Stop.hears_bump w c r p).trans hh), answer_reply_none ρ _ w hh, map_pure]
  · rw [answer_reply_word ρ _ (w.bump I Dt) hc' ((Stop.hears_bump w c r p).trans hh), answer_reply_word ρ _ w hc hh,
      map_pure]
    rfl
  · rw [answer_reply ρ _ (w.bump I Dt) hc' ((Stop.hears_bump w c r p).trans hh), answer_reply ρ _ w hc hh,
      Stop.drawn_bump hd, bind_map_left, map_bind]
    congr 1
    funext w₁
    have hdith : (mode' ρ U true aim 0).dither (w₁.bump I Dt) (took a r) = (mode' ρ U true aim 0).dither w₁ (took a r) := rfl
    rw [hdith, map_bind]
    congr 1
    funext v
    exact Stop.settle_bump (a := MoulinMajority.Adaptive.heard a r p v) hd kk
theorem Stop.host_bump {w : World G} {s : U.σ} {c : ℕ} {r : Broadcast G} {p : Private G} {a : PrepRun G}
    (hc : w.runs[c]? = some a) (hd : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid ≠ some I) :
    Stop.host ρ U aim (.reply c r p) (w.bump I Dt, s) =
      (Stop.host ρ U aim (.reply c r p) (w, s)).map fun r => (r.1, r.2.1.bump I Dt, r.2.2) := by
  simp only [Stop.host, step]
  rw [Stop.answer_bump hc hd, StateT.run_map]
  show PMF.map _ (PMF.map _ _) = PMF.map _ (PMF.map _ _)
  rw [PMF.map_comp, PMF.map_comp]
  rfl

theorem Stop.pass_runs (μ : Mode G Id) (w : World G) (a : PrepRun G) (κ : PrepResult G) : (w.commit μ a κ).2.runs = w.runs := by
  rcases e : a.transcript.sid with _ | J
  · rw [pass_none _ _ e]; rfl
  · rw [pass_eq _ _ e]
    simp only [World.firstAt]
    split_ifs <;> rfl
theorem Stop.settle_runs (μ : Mode G Id) (w : World G) (c : ℕ) (a : PrepRun G) (p : PreCommit G (PrepResult G)) :
    ∃ x : PrepRun G, (w.settle μ c a p).2.runs = w.runs.set c x ∧ x.transcript = a.transcript := by
  cases p with
  | send s k => exact ⟨{ a with wait := some k, log := (s, s.body (w.own a)) :: a.log }, by rw [settle_fly]; rfl, rfl⟩
  | fail => exact ⟨a, by rw [settle_fail]; rfl, rfl⟩
  | done κ => exact ⟨{ a with result := some κ }, by rw [settle_done, Stop.pass_runs], rfl⟩
  | ask x k => exact x.elim
theorem Stop.moves_reply_runs {w : World G} {c : ℕ} {r : Broadcast G} {p : Private G} {a : PrepRun G}
    (hc : w.runs[c]? = some a) {y : Response G × World G} (h : Moves ρ w (.reply c r p) y) :
    y.2.runs = w.runs ∨ ∃ x : PrepRun G, y.2.runs = w.runs.set c x ∧
      (x.transcript = a.transcript ∨ x.transcript = (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G)) := by
  obtain ⟨μ, rfl⟩ := h
  rcases hh : w.hears c r p with _ | (s | kk)
  · exact .inl (by rw [answer_reply_none ρ μ w hh]; rfl)
  · exact .inr ⟨{ a with wait := none }, by rw [answer_reply_word ρ μ w hc hh]; rfl, .inl rfl⟩
  · rw [answer_reply ρ μ w hc hh]
    right
    have hdr : ∀ d : Transcript G, (World.drawn μ w d).runs = w.runs := fun d => by
      unfold World.drawn
      split
      · split_ifs <;> rfl
      · rfl
    obtain ⟨x, hx, hxd⟩ := Stop.settle_runs μ (World.drawn μ w ⟨a.transcript.task, r :: a.transcript.past⟩) c
      (MoulinMajority.Adaptive.heard a r p (if MoulinMajority.Adaptive.Draws a then μ.dither (World.drawn μ w ⟨a.transcript.task, r :: a.transcript.past⟩) (took a r) else a.own.2)) kk
    exact ⟨x, by rw [← hdr ⟨a.transcript.task, r :: a.transcript.past⟩]; exact hx, .inr hxd⟩

theorem Stop.reply_off_help (keeps : Keeps) (hG : G.Ok) (hρ : Fitting ρ) {N : ℕ} (w : World G) (s : U.σ) (c : ℕ)
    (r : Broadcast G) (p : Private G) (a : PrepRun G) (hw : Stop.InFamily ρ I v D w) (hc : w.runs[c]? = some a)
    (hr : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid ≠ some I) : Stop.StepOk ρ aim I v D N w s (.reply c r p) := by
  refine .inl ⟨fun δ => Stop.host_bump (Dt := D δ) hc hr, fun r' hr' b hb => ?_⟩
  have hm := (keeps G ρ hG hρ).2.2 U _ _ (w, s) r' hr'
  have har : a.transcript.sid ≠ some I := by
    by_cases h0 : a.transcript.past = []
    · simp [Transcript.sid, h0]
    · have e := Stop.rid_append [r] h0
      simp only [List.singleton_append] at e
      rwa [← e]
  obtain ⟨hn, hbm, hbr, hd, hC, hy⟩ := hb
  rcases Stop.moves_reply_runs hc hm with e | ⟨x, e, hx⟩
  · rw [e] at hbm
    exact hw.2.2.2 b ⟨hn, hbm, hbr, hd, hC, hy⟩
  · rw [e] at hbm
    rcases List.mem_or_eq_of_mem_set hbm with hb' | rfl
    · exact hw.2.2.2 b ⟨hn, hb', hbr, hd, hC, hy⟩
    · rcases hx with hx | hx <;> rw [hx] at hbr
      · exact har hbr
      · exact hr hbr
end MoulinMajority.Adaptive
