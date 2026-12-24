import MoulinHelped.Proof.Simulation.All
/-! # The middle game with true tags and pads

The middle game of the simulation also makes the tags and the pads of fast rounds ideal. Liveness needs neither step, so the middle game
here keeps them as they are. It draws the outputs of each session at its first commit from their ideal laws, and the wide masks of a key
generation at once. -/
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Live
open Classical Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.Check (factor one_le_factor)
open scoped ENNReal
variable {G : Setup} (g : Oracles)

abbrev midHooks : Hooks G X := plainHooks midWide
def midOn (aim : Aim G) : Mode G (Laws (laterOn G g midHooks)) := let U := laterOn G g midHooks; let μ := mode' Task.plan U true aim G.maxRuns
  { μ with firstCommit := fun w a κ => do
      let v ← μ.firstCommit w a κ; let u ← U.pick (each 1301 fun _ => gauss sW)
      pure (v + fun j => Pi.single .wideMask (if a.transcript.task matches .keygen _ ∧ a.transcript.task.IsLeader j then wideVals u else 0)) }
def midMode : Mode G (Laws (laterOn G g midHooks)) := midOn g fun w => w.idealOn Task.blurred
section
variable {g}
theorem link_mid_plain : (midMode (G := G) g).Plain := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem mid_first_state (w : World G) (a κ) (z : State G × Bool) : ∀ r ∈ ((midMode g).firstCommit w a κ z).support,
    r.2 = if w.Sound Task.plan a.transcript then z else (z.1, true) := by
  intro r hr
  obtain ⟨⟨v, z₁⟩, h1, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨⟨u, z₂⟩, h2, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff ..).1 h2
  obtain rfl : r = (_, z₂) := (PMF.mem_support_pure_iff ..).1 hr
  obtain rfl : z₁ = z₂ := congrArg Prod.snd e
  change (v, z₁) ∈ ((if true ∧ ¬ _ then _ else if _ then _ else _ : Laws (laterOn G g midHooks) _) z).support at h1
  by_cases sd : w.Sound Task.plan a.transcript
  · rw [if_neg fun c => c.2 sd] at h1
    rw [if_pos sd]
    split_ifs at h1
    · obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff ..).1 h1; exact (congrArg Prod.snd e).symm
    · exact congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 h1)
  · rw [if_pos ⟨rfl, sd⟩] at h1
    rw [if_neg sd]
    exact congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 h1)
end
section
variable (a b : Bool → X Vals)
theorem settle_wide (c : ℕ) (p : PostCommit G (Option ReadyBatch)) : State.settle (plainHooks a) c p = State.settle (plainHooks b) c p := by
  induction p with
  | done _ => rfl
  | fail => rfl
  | send f k _ => rfl
  | ask x k ih => funext s; simp only [State.settle, ih]; rfl
theorem brief_wideP (c : ℕ) (x : Vals) (p : PostCommit G Unit) : State.fastSettle (plainHooks a) c x p = State.fastSettle (plainHooks b) c x p := by
  induction p with
  | done _ => rfl
  | fail => rfl
  | send f k _ => rfl
  | ask z k ih => funext s; simp only [State.fastSettle, ih]; rfl
theorem answer_wide (x : OnlineMove G) (s : State G) : State.answer (plainHooks a) x s = State.answer (plainHooks b) x s := by
  cases x with
  | ora z => rfl
  | look => rfl
  | peek c r => rw [answer_peek, answer_peek]; split; exacts [by rw [peek_lift (η := plainHooks a) (η' := plainHooks b) (fun _ => rfl) fun _ => rfl], rfl]
  | next c r p => simp only [State.answer, settle_wide a b]
  | sign c ts m => simp only [State.answer, settle_wide a b]
  | fastSign c ts m x => simp only [State.answer, brief_wideP a b]
  | fastNext c r x => simp only [State.answer, brief_wideP a b]
def keyEntryP (e : Entry G) (s : State G) (o : OutputShares) : PMF (Response G × State G) :=
  fixed g (State.settle (plainHooks fun _ => drawWideMask) s.runs.length ((fun _ => none) <$> keygenFinish e.transcript.task e.party (e.transcript.reply 1).sid e.runNo e.keyNo)
    { s with runs := s.runs ++ [⟨e.party, e.transcript, (e.runNo, o), [], none, none⟩] })
theorem enter_makeP {e : Entry G} (h : e.transcript.task.cap.1 = 0) (s : State G) : fixed g (State.enter (plainHooks a) e s) =
    (fixed g (a (e.transcript.task.IsLeader e.party))).bind fun u => keyEntryP g e s (e.out + Pi.single .wideMask u) := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  cases t with
  | keygen ρ =>
    simp only [State.enter, fixed_bind, fixed_map, PMF.bind_map, settle_wide a fun _ => drawWideMask]
    rfl
  | batch => cases h
  | reshare => cases h
theorem enter_otherP {e : Entry G} (h : e.transcript.task.cap.1 ≠ 0) (s : State G) :
    State.enter (plainHooks a) e s = State.enter (plainHooks b) e s := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  cases t with
  | keygen ρ => exact (h rfl).elim
  | batch => simp only [State.enter, settle_wide a b]
  | reshare => simp only [State.enter, settle_wide a b]
end
variable {w w' : World G} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G} {tk : Task G → Party G → Bool}
theorem enter_leP {β : Type} {FL FM : β × World G × State G × Bool → ℝ≥0∞} (H : Carries FL FM) (f : Response G → β)
    (hw : w.Sane Task.plan) (ha : a ∈ w.runs) (hκ : a.result = some κ) (hI : a.transcript.sid = some I) {P : ℕ → Prop}
    (hP : ∀ no y, w.committed[no]? = some y → y.1.1.cap.1 = 0 →
      (P no ↔ w.Pending no ∨ no = (w.entryAt I a κ).runNo ∧ a.transcript.task.Heads a.party)) (s : State G × Bool) (J : ℕ → Vals) :
    avg ((laterOn G g (plainHooks fun _ => drawWideMask)).enter (w.entryAt I a κ) s) (fun r => FL (f r.1, w, r.2)) ≤
      factor ^ (G.maxKeys - w.keyed + if a.transcript.task.Heads a.party then 1 else 0) * avg (wideTable G) fun n =>
        avg ((laterOn G g midHooks).enter ((w.noised (mixed P n J)).entryAt I a κ) s) fun r =>
          FM (f r.1, w.noised (mixed P n J), r.2) := by
  have mem := (hw.passed.2 I).2 ⟨a, ha, hI, by rw [hκ]; rfl⟩
  obtain ⟨v₀, hv, -⟩ := lookup_idxOf mem
  have et := front_task hI
  simp only [entry_noised mem, et, laterOn, Up.mean_map]
  generalize he : w.entryAt I a κ = e at hP ⊢
  have hno : w.committed[e.runNo]? = some (I, v₀) := he ▸ hv
  have cap : e.transcript.task.cap = a.transcript.task.cap := he ▸ (congrArg Task.cap (Transcript.after_t _)).trans a.transcript.task.after_facts.2.2.2.2.2
  have e0 (h : a.transcript.task.cap.1 = 0) : e.transcript = a.transcript := he ▸ Transcript.after_plain (by
    revert h; rcases a.transcript.task with _ | _ | _ <;> simp [Task.cap])
  have e2 : e.party = a.party := he ▸ rfl
  by_cases hh : a.transcript.task.Heads a.party
  · have e1 := e0 hh.1
    have lt : e.runNo < G.maxRuns := (List.getElem?_eq_some_iff.1 hno).1.trans_le (passed_le hw)
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
    have done : ¬ w.Pending e.runNo := fun ⟨y, hy, _, h⟩ => by
      obtain rfl := Option.some.inj (hno.symm.trans hy)
      exact h ⟨a.transcript, a.party, hI, et.symm ▸ hh.2, a, ((hw.runs c a hc).mate (Transcript.rid_isSome.1 (by rw [hI]; rfl))).1, by rw [hκ]; rfl⟩
    have isOn : P e.runNo := (hP _ _ hno (et.symm ▸ hh.1)).2 (.inr ⟨rfl, hh⟩)
    let Φ (u : Fin 1301 → ℤ) (n : Wides.Table G) := avg (keyEntryP g e s.1 (e.out + Pi.single .wideMask (wideVals u))) fun r =>
      FM (f r.1, w.noised (mixed w.Pending n (update J e.runNo (wideVals u))), r.2, s.2)
    have left : avg (fixed g (State.enter (plainHooks fun _ => drawWideMask) e s.1)) (fun r => FL (f r.1, w, r.2, s.2)) ≤
        factor ^ (G.maxKeys - w.keyed) * avg builtWide fun u => avg (wideTable G) (Φ u) := by
      rw [enter_makeP g _ (e1.symm ▸ hh.1), fixed_drawWide, Up.mean_bind, Up.mean_map, ← Up.mean_mul]
      refine Up.mean_mono _ fun u _ => (Up.mean_mono _ fun r _ => H _ w _ (update J e.runNo (wideVals u)) hw).trans_eq ?_
      rw [Up.mean_mul, Up.mean_comm]
    refine left.trans ?_
    rw [if_pos hh, pow_succ, mul_assoc]
    refine mul_le_mul_right ((built_le _).trans_eq (congrArg _ ?_)) _
    rw [table_update lt]
    refine Up.mean_congr _ fun u _ => Up.mean_congr _ fun n _ => ?_
    have lead : decide (e.transcript.task.IsLeader e.party) = true := decide_eq_true (by rw [e1, e2]; exact hh.2)
    rw [enter_makeP g midWide (by exact e1.symm ▸ hh.1)]
    simp only [lead, midWide, if_true, Up.fixed_pure, PMF.pure_bind, Pi.single_zero, add_zero, widened, hh, mixed, isOn,
      nth_update]
    rw [noised_congr (z' := mixed w.Pending n (update J e.runNo (wideVals u))) fun no y hy h0 => ?_]
    · rfl
    · by_cases hn : no = e.runNo
      · subst hn
        simp only [mixed, isOn, done, if_true, if_false, nth_update, update_self]
      · simp only [mixed, hP no y hy h0, hn, false_and, or_false, nth_update, if_false, update_of_ne hn]
  · have same : State.enter (plainHooks fun _ => drawWideMask) e s.1 = State.enter (plainHooks midWide) e s.1 ∨ e.transcript.task.cap.1 = 0 :=
      (Classical.em _).symm.imp (fun h => enter_otherP _ _ h _) id
    have eq : fixed g (State.enter (plainHooks fun _ => drawWideMask) e s.1) = fixed g (State.enter (plainHooks midWide) e s.1) := by
      rcases same with h | h
      · rw [h]
      · have : decide (e.transcript.task.IsLeader e.party) = false := decide_eq_false fun l => hh (by rw [← e0 (cap ▸ h), ← e2]; exact ⟨h, l⟩)
        rw [enter_makeP g _ h, enter_makeP g _ h, this]; rfl
    simp only [widened, hh, if_false, Pi.single_zero, add_zero, eq]
    rw [Up.mean_comm, ← Up.mean_mul]
    refine Up.mean_mono _ fun r _ => (H _ w _ J hw).trans_eq (congrArg _ (Up.mean_congr _ fun n _ => ?_))
    rw [noised_congr (z' := mixed P n J) fun no y hy h0 => by simp only [mixed, hP no y hy h0, hh, and_false, or_false]]
theorem wide_leftP : (leftMode (G := G) g).Plain := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem wide_midP : (midOn (G := G) g World.ideal).Plain := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem wide_firstP (w : World G) (q) (s : State G × Bool) : (midOn g World.ideal).firstCommit { w with committed := q } a κ s =
    ((leftMode g).firstCommit w a κ s).bind fun r => idealWide.map fun u => (r.1 + widened a.transcript.task (wideVals u), r.2) := by
  have e : (mode' Task.plan (laterOn G g midHooks) true World.ideal G.maxRuns).firstCommit { w with committed := q } a κ s =
      (leftMode g).firstCommit w a κ s := rfl
  refine (laws_bind (U := laterOn G g midHooks) _ _ s).trans ?_
  rw [e]
  congr 1; funext r
  refine (laws_bind (U := laterOn G g midHooks) _ _ _).trans ((PMF.bind_map _ _ _).trans ?_)
  congr 1; funext u
  refine congrArg (fun v => PMF.pure (r.1 + v, r.2)) (funext fun j => congrArg _ ?_)
  generalize a.transcript.task = t
  cases t <;> simp [Task.Heads, Task.cap]
variable {x : Move G} {FL FM : x.Reply × World G × State G × Bool → ℝ≥0∞}
theorem wide_passP (fronts : Fronts) (hG : G.Ok) (H : Carries FL FM) (hw : w.Sane Task.plan) (h : w.Passing tk w' a κ I)
    (f : Response G → x.Reply) (s : State G × Bool) (J : ℕ → Vals) :
    avg (MoveOutcome.rest w (leftMode g) s (.pass w' a κ f)) FL ≤ factor ^ (G.maxKeys - w.keyed) * avg (wideTable G) fun n =>
      avg (MoveOutcome.rest (w.noised (mixed w.Pending n J)) (midOn g World.ideal) s (.pass (w'.noised (mixed w.Pending n J)) a κ f)) FM := by
  have hp := h.grows.passed
  have cost (w₁ : World G) (e : w₁.keyed = w'.keyed) (sane : w₁.Sane Task.plan) :
      G.maxKeys - w.keyed = G.maxKeys - w₁.keyed + if a.transcript.task.Heads a.party then 1 else 0 := by
    have h1 := (fronts G w₁ (fun _ _ => true) .look hG sane).1
    have h2 : w'.keyed = w.keyed + if a.transcript.task.Heads a.party then 1 else 0 := by
      rw [h.keyed]; generalize a.transcript.task = t; cases t <;> simp [Task.Heads, Task.cap]
    omega
  have sane := h.sane
  refine (mean_pass (leftMode g) w s f h.run.2.2 FL).trans_le (le_of_le_of_eq ?_
    (congrArg _ (Up.mean_congr _ fun n _ => (mean_pass (midOn g World.ideal) _ s f h.run.2.2 FM).symm)))
  simp only [noised_look]
  rw [← hp] at sane
  split_ifs at sane ⊢ with hl
  · have mem := (sane.passed.2 I).2 ⟨a, h.run.1, h.run.2.2, by rw [h.run.2.1]; rfl⟩
    rw [cost w' rfl sane]
    exact enter_leP g H f sane h.run.1 h.run.2.1 h.run.2.2 (fun no y hy h0 => by
      rw [pending_pass h (hp ▸ hy) h0, idx_iff sane mem hy]) s J
  · refine le_of_le_of_eq ?_ (congrArg _ (Up.mean_congr _ fun n _ => ((congrArg (avg · _) (wide_firstP g w' _ s)).trans
      ((Up.mean_bind ..).trans (Up.mean_congr _ fun r _ => Up.mean_map ..))).symm))
    refine le_of_le_of_eq ?_ ((Up.mean_mul ..).trans (congrArg _ (Up.mean_comm ..)))
    refine Up.mean_mono _ fun r _ => ?_
    have sw := sane r.1
    have lt : w.committed.length < G.maxRuns := by
      have := passed_le sw
      simp only [World.with, List.length_append, List.length_singleton, hp] at this
      omega
    have mem : I ∈ (w'.with I r.1).committed.map (·.1) := by simp [World.with]
    have fresh (y) (hy : y ∈ w.committed) : y.1 ≠ I := fun e => hl (by
      obtain ⟨v, -, hv⟩ := lookup_idxOf (List.mem_map.2 ⟨y, hy, e⟩); rw [hp, hv]; rfl)
    rw [cost (w'.with I r.1) rfl sw]
    refine (enter_leP g H f sw h.run.1 h.run.2.1 h.run.2.2 (P := fun no => w.Pending no ∨ no = w.committed.length)
      (fun no y hy h0 => ?_) r.2 J).trans_eq (congrArg _ ?_)
    · rw [← idx_iff sw mem hy]
      by_cases hn : no < w.committed.length
      · have hy' : w.committed[no]? = some y := by rwa [World.with, hp, List.getElem?_append_left hn] at hy
        have same : (w'.with I r.1).Pending no ↔ w'.Pending no := by
          simp only [World.Pending, World.with, hp, List.getElem?_append_left hn]; rfl
        simp only [hn.ne, or_false, same, pending_pass h hy' h0]
      · have hlen := (List.getElem?_eq_some_iff.1 hy).1
        simp only [World.with, hp, List.length_append, List.length_singleton] at hlen
        obtain rfl : no = w.committed.length := by omega
        obtain rfl : (I, r.1) = y := by simpa [World.with, hp] using hy
        refine iff_of_true (.inr rfl) ((Classical.em _).symm.imp (fun hn => ⟨_, hy, h0, hn⟩) fun hn => ⟨rfl, ?_⟩)
        obtain ⟨d, j, hd, hl', he⟩ := hn
        rcases h.fresh.2 d j he with ⟨b, hb, hk⟩ | ⟨-, rfl⟩
        · obtain ⟨y, hy, e⟩ := List.mem_map.1 ((hw.passed.2 I).2 ⟨b, (mate_spec hb).1, (mate_spec hb).2.2.2.trans hd, hk⟩)
          exact (fresh y hy e).elim
        · exact front_task h.run.2.2 ▸ ⟨h0, hl'⟩
    · refine (table_update lt _).trans ((Up.mean_comm ..).trans ?_)
      refine Up.mean_congr _ fun n _ => Up.mean_congr _ fun u _ => ?_
      have e : mixed (fun no => w.Pending no ∨ no = w.committed.length) (update n ⟨_, lt⟩ u) J =
          update (mixed w.Pending n J) w'.committed.length (wideVals u) := funext fun no => by
        by_cases hn : no = w.committed.length
        · subst hn; simp [mixed, nth_update, hp]
        · simp [mixed, nth_update, hp, hn]
      rw [e, ← noised_with, front_task h.run.2.2]
      rfl

theorem wides_stepP (fronts : Fronts) (hG : G.Ok) (H : Carries FL FM) (hw : w.Sane Task.plan) (s : State G × Bool) (J : ℕ → Vals) :
    avg (step Task.plan (leftMode g) x (w, s)) FL ≤ factor ^ (G.maxKeys - w.keyed) * avg (wideTable G) fun n =>
      avg (step Task.plan (midOn g World.ideal) x (w.noised (mixed w.Pending n J), s)) FM := by
  have right (n : Wides.Table G) : avg (step Task.plan (midOn g World.ideal) x (w.noised (mixed w.Pending n J), s)) FM =
      avg (w.ahead s.1.takes x) fun y => avg (MoveOutcome.rest (w.noised (mixed w.Pending n J)) (midOn g World.ideal) s
        (y.put (w.noised (mixed w.Pending n J)).committed)) FM :=
    (congrArg (avg · FM) ((step_parts (wide_midP g) x _ s).trans (congrArg (PMF.bind · _) (ahead_put w _ x _)))).trans
      ((Up.mean_bind ..).trans (Up.mean_map ..))
  refine ((congrArg (avg · FL) (step_parts (wide_leftP g) x w s)).trans (Up.mean_bind ..)).trans_le
    (le_of_le_of_eq ?_ ((Up.mean_mul ..).trans (congrArg _ ((Up.mean_comm ..).trans (Up.mean_congr _ fun n _ => (right n).symm)))))
  refine Up.mean_mono _ fun y hy => ?_
  have facts := (fronts G w _ x hG hw).2 y hy
  cases y with
  | said r w' =>
    obtain ⟨sane, goes, keyed, back⟩ := facts
    have same : w'.Pending = w.Pending := funext fun no => by
      simp only [World.Pending, goes.passed, show ∀ d j, w'.Entered d j ↔ w.Entered d j from fun d j => ⟨back d j, goes.entered d j⟩]
    refine (Up.mean_pure ..).trans_le ((H r w' s J sane).trans_eq ?_)
    rw [keyed, same]
    refine congrArg _ (Up.mean_congr _ fun n _ => Eq.trans ?_ (Up.mean_pure ..).symm)
    simp only [World.noised, goes.passed]
    rfl
  | late y f =>
    have e : (laterOn G g midHooks).after y s = (laterOn G g (plainHooks fun _ => drawWideMask)).after y s :=
      congrArg (fun p => (fixed g p).map _) (answer_wide midWide (fun _ => drawWideMask) y s.1)
    refine (Up.mean_map ..).trans_le (le_of_le_of_eq (Up.mean_mono _ fun r _ => H _ w r.2 J hw) ((Up.mean_mul ..).trans
      (congrArg _ ((Up.mean_comm ..).trans (Up.mean_congr _ fun n _ => ?_)))))
    exact ((Up.mean_map ..).trans (congrArg (avg · _) e)).symm
  | pass w' a κ f =>
    obtain ⟨I, h⟩ := facts
    refine (wide_passP g fronts hG H hw h f s J).trans_eq (congrArg _ (Up.mean_congr _ fun n _ => ?_))
    simp only [MoveOutcome.put, World.noised, h.grows.passed]

theorem wides_plain {α : Type} (pay : α → State G × Bool → ℝ≥0∞) (A : Prog (Move G) Move.Reply α) (s) (hG : G.Ok) :
    worth Task.plan (leftMode g) pay A s ≤ .ofReal (Real.exp (G.maxKeys * 2 ^ (-89.29 : ℝ))) * worth Task.plan (midOn g World.ideal) pay A s := by
  have all : Carries (fun r : Unit × World G × State G × Bool => val (step Task.plan (leftMode g)) (fun a z => pay a z.2) A r.2)
      fun r => val (step Task.plan (midOn g World.ideal)) (fun a z => pay a z.2) A r.2 := by
    induction A with
    | ret a =>
      intro _ w s J _
      refine (val_ret ..).trans_le (le_of_le_of_eq (le_mul_of_one_le_left' (one_le_pow₀ one_le_factor))
        (congrArg _ ((Up.mean_const (wideTable G) (pay a s)).symm.trans (Up.mean_congr _ fun n _ => (val_ret
          (step Task.plan (midOn g World.ideal)) (fun a z => pay a z.2) a (w.noised (mixed w.Pending n J), s)).symm))))
    | draw q k ih =>
      intro r w s J hw
      exact (val_draw ..).trans_le (le_of_le_of_eq (Up.mean_mono _ fun b _ => ih b r w s J hw) ((Up.mean_mul ..).trans
        (congrArg _ ((Up.mean_comm ..).trans (Up.mean_congr _ fun n _ => (val_draw ..).symm)))))
    | ask x k ih =>
      intro r w s J hw
      exact (val_ask ..).trans_le (le_of_le_of_eq (wides_stepP g (fronts_of keeps planned) hG
        (FL := fun r => val _ _ (k r.1) r.2) (FM := fun r => val _ _ (k r.1) r.2)
        (fun r w s J hw => ih r () w s J hw) hw s J) (congrArg _ (Up.mean_congr _ fun n _ => (val_ask ..).symm)))
  refine (all () World.empty s 0 (keeps G _ hG (planned G hG)).1).trans_eq ?_
  rw [← factor_eq]
  exact congrArg _ (Up.mean_const (wideTable G) (worth Task.plan (midOn g World.ideal) pay A s))
theorem sums_plain {α : Type} (pay : α → State G × Bool → ℝ≥0∞) (A : Prog (Move G) Move.Reply α) (s) (hG : G.Ok) :
    worth Task.plan (midOn g World.ideal) pay A s ≤ .ofReal (Real.exp (G.maxBatches * 2 ^ (-76.4 : ℝ))) * worth Task.plan (midMode g) pay A s := by
  have c1 : 1 ≤ ENNReal.ofReal (Real.exp (2 ^ (-76.4 : ℝ))) := ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))
  refine (Round.hop keeps planned passed hG (μ := midOn g World.ideal) (μ' := midMode g) ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩ (fun w a κ s F ok => ?_) c1 pay A s).trans_eq ?_
  · have form (aim : Aim G) : avg ((midOn g aim).firstCommit w a κ s) F =
        avg ((mode' Task.plan (laterOn G g midHooks) true aim G.maxRuns).firstCommit w a κ s) fun r => avg (each 1301 fun _ => gauss sW) fun u =>
          F (r.1 + fun j => Pi.single .wideMask (if a.transcript.task matches .keygen _ ∧ a.transcript.task.IsLeader j then wideVals u else 0), r.2) :=
      (Up.mean_bind ..).trans (congrArg _ (funext fun r => (Up.mean_bind ..).trans ((Up.mean_map ..).trans
        (congrArg _ (funext fun u => Up.mean_pure ..)))))
    have one : 1 ≤ (if a.transcript.task.cap.1 = 1 then ENNReal.ofReal (Real.exp (2 ^ (-76.4 : ℝ))) else 1) := by split_ifs; exacts [c1, le_rfl]
    rw [midMode, form, form]
    generalize hc : (if a.transcript.task.cap.1 = 1 then ENNReal.ofReal (Real.exp (2 ^ (-76.4 : ℝ))) else 1) = c at one ⊢
    simp only [mode']
    split_ifs
    · exact le_mul_of_one_le_left' one
    · refine (Up.mean_map ..).trans_le (le_of_le_of_eq ?_ (congrArg _ (Up.mean_map ..).symm))
      refine (Up.mean_bind ..).trans_le (le_of_le_of_eq ?_ (congrArg _ (Up.mean_bind ..).symm))
      exact hc ▸ Round.ideal_le hG w a κ ok _
    · exact le_mul_of_one_le_left' one
  · rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
end MoulinHelped.Live
