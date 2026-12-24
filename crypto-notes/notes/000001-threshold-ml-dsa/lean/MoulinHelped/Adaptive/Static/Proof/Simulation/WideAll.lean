-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.WideAll`.
import Common.Hops.Proof.LawSim
import MoulinHelped.Adaptive.Static.Proof.Simulation.FrontMove
import MoulinHelped.Adaptive.Static.Proof.Simulation.WideEnter
open Common.Hop MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Check (factor one_le_factor)
open scoped ENNReal
variable {G : Setup} (g : Oracles) {w w' : World G} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G} {tk : Task G → Party G → Bool}

theorem wide_left : (bareMode (G := G) g).Plain := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem wide_mid : (midOn (G := G) g (Aim.bare World.ideal)).Plain := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem wide_first (w : World G) (q) (s : State G × Bool) : (midOn g (Aim.bare World.ideal)).firstCommit { w with committed := q } a κ s =
    ((bareMode g).firstCommit w a κ s).bind fun r => idealWide.map fun u => (r.1 + widened a.transcript.task (wideVals u), r.2) := by
  have e : (modeOn g midHooks (Aim.bare World.ideal)).firstCommit { w with committed := q } a κ s =
      (bareMode g).firstCommit w a κ s := rfl
  refine (laws_bind (U := laterOn G g midHooks) _ _ s).trans ?_
  rw [e]
  congr 1; funext r
  refine (laws_bind (U := laterOn G g midHooks) _ _ _).trans ((PMF.bind_map _ _ _).trans ?_)
  congr 1; funext u
  refine congrArg (fun v => PMF.pure (r.1 + v, r.2)) (funext fun j => congrArg _ ?_)
  generalize a.transcript.task = t
  cases t <;> simp [Task.Heads, Task.cap]
theorem pending_pass (h : w.Passing tk w' a κ I) {no : ℕ} {y} (hy : w.committed[no]? = some y) (h0 : y.1.1.cap.1 = 0) :
    w.Pending no ↔ w'.Pending no ∨ y.1 = I ∧ a.transcript.task.Heads a.party := by
  have et := front_task h.run.2.2
  constructor
  · rintro ⟨y', hy', -, hn⟩
    obtain rfl := Option.some.inj (hy.symm.trans hy')
    refine (Classical.em _).imp (fun hp => ⟨y, h.grows.passed.symm ▸ hy, h0, hp⟩) fun hp => ?_
    obtain ⟨d, j, hd, hl, he⟩ := not_not.1 hp
    obtain ⟨e1, rfl⟩ := (h.fresh.2 d j he).resolve_left fun he => hn ⟨d, j, hd, hl, he⟩
    have e : y.1 = I := Option.some.inj (hd.symm.trans e1)
    exact ⟨e, by rw [← et, ← e]; exact ⟨h0, hl⟩⟩
  · rintro (⟨y', hy', -, hn⟩ | ⟨e, hh⟩)
    · obtain rfl := Option.some.inj (hy.symm.trans (h.grows.passed ▸ hy'))
      exact ⟨y, hy, h0, fun ⟨d, j, hd, hl, he⟩ => hn ⟨d, j, hd, hl, h.grows.entered d j he⟩⟩
    · refine ⟨y, hy, h0, fun ⟨d, j, hd, hl, b, hb, hk⟩ => h.fresh.1 ⟨b, ?_, hk⟩⟩
      rw [e, et] at hl
      obtain rfl : j = a.party := WithTop.coe_injective (hl.symm.trans hh.2)
      exact (mate_of_rid (h.run.2.2.trans (e ▸ hd.symm)) _).trans hb
theorem idx_iff (hw : w.Sane Task.plan) (hI : I ∈ w.committed.map (·.1)) {no : ℕ} {y} (hy : w.committed[no]? = some y) :
    y.1 = I ↔ no = (w.entryAt I a κ).runNo := by
  obtain ⟨v, hv, -⟩ := lookup_idxOf hI
  refine ⟨fun e => ?_, fun e => by subst e; exact congrArg Prod.fst (Option.some.inj (hy.symm.trans hv))⟩
  have h1 : (w.committed.map (·.1))[no]? = some I := by rw [List.getElem?_map, hy, ← e]; rfl
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h1
  exact (hw.passed.1.idxOf_getElem _ lt).symm

theorem mean_pass {U : Above G} (μ : Mode G (Laws U)) (w₀ : World G) (s : U.σ) {x : Move G} (f : Response G → x.Reply)
    (hI : a.transcript.sid = some I) (F : x.Reply × World G × U.σ → ℝ≥0∞) : avg (MoveOutcome.rest w₀ μ s (.pass w a κ f)) F =
      if (w.committed.lookup I).isSome then avg (U.enter (w.entryAt I a κ) s) fun r => F (f r.1, w, r.2) else
        avg (μ.firstCommit w a κ s) fun r => avg (U.enter ((w.with I r.1).entryAt I a κ) r.2) fun y => F (f y.1, w.with I r.1, y.2) := by
  simp only [MoveOutcome.rest, hI, Option.elim, Up.mean_bind, Up.mean_map]
  split_ifs <;> simp only [Up.mean_pure', Up.mean_map]
theorem noised_look (z : ℕ → Vals) : ((w.noised z).committed.lookup I).isSome = (w.committed.lookup I).isSome := by
  have key (l : List (SessionId G × (Party G → OutputShares))) : (l.lookup I).isSome = decide (I ∈ l.map (·.1)) := by
    induction l with
    | nil => rfl
    | cons y l ih =>
      obtain ⟨J, v⟩ := y
      by_cases h : I = J
      · subst h; simp
      · rw [List.lookup_cons, beq_eq_false_iff_ne.2 h]
        simpa only [List.map_cons, List.mem_cons, h, false_or] using ih
  rw [key, key, noised_rids]

variable {x : Move G} {FL FM : x.Reply × World G × State G × Bool → ℝ≥0∞}
theorem wide_pass (fronts : Fronts) (hG : G.Ok) (H : Carries FL FM) (hw : w.Sane Task.plan) (h : w.Passing tk w' a κ I)
    (f : Response G → x.Reply) (s : State G × Bool) (J : ℕ → Vals) :
    avg (MoveOutcome.rest w (bareMode g) s (.pass w' a κ f)) FL ≤ factor ^ (G.maxKeys - w.keyed) * avg (wideTable G) fun n =>
      avg (MoveOutcome.rest (w.noised (mixed w.Pending n J)) (midOn g (Aim.bare World.ideal)) s (.pass (w'.noised (mixed w.Pending n J)) a κ f)) FM := by
  have hp := h.grows.passed
  have cost (w₁ : World G) (e : w₁.keyed = w'.keyed) (sane : w₁.Sane Task.plan) :
      G.maxKeys - w.keyed = G.maxKeys - w₁.keyed + if a.transcript.task.Heads a.party then 1 else 0 := by
    have h1 := (fronts G w₁ (fun _ _ => true) .look hG sane).1
    have h2 : w'.keyed = w.keyed + if a.transcript.task.Heads a.party then 1 else 0 := by
      rw [h.keyed]; generalize a.transcript.task = t; cases t <;> simp [Task.Heads, Task.cap]
    omega
  have sane := h.sane
  refine (mean_pass (bareMode g) w s f h.run.2.2 FL).trans_le (le_of_le_of_eq ?_
    (congrArg _ (Up.mean_congr _ fun n _ => (mean_pass (midOn g (Aim.bare World.ideal)) _ s f h.run.2.2 FM).symm)))
  simp only [noised_look]
  rw [← hp] at sane
  split_ifs at sane ⊢ with hl
  · have mem := (sane.passed.2 I).2 ⟨a, h.run.1, h.run.2.2, by rw [h.run.2.1]; rfl⟩
    rw [cost w' rfl sane]
    exact enter_le g H f sane h.run.1 h.run.2.1 h.run.2.2 (fun no y hy h0 => by
      rw [pending_pass h (hp ▸ hy) h0, idx_iff sane mem hy]) s J
  · refine le_of_le_of_eq ?_ (congrArg _ (Up.mean_congr _ fun n _ => ((congrArg (avg · _) (wide_first g w' _ s)).trans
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
    refine (enter_le g H f sw h.run.1 h.run.2.1 h.run.2.2 (P := fun no => w.Pending no ∨ no = w.committed.length)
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

theorem wides_step (fronts : Fronts) (hG : G.Ok) (H : Carries FL FM) (hw : w.Sane Task.plan) (s : State G × Bool) (J : ℕ → Vals) :
    avg (step Task.plan (bareMode g) x (w, s)) FL ≤ factor ^ (G.maxKeys - w.keyed) * avg (wideTable G) fun n =>
      avg (step Task.plan (midOn g (Aim.bare World.ideal)) x (w.noised (mixed w.Pending n J), s)) FM := by
  have right (n : Wides.Table G) : avg (step Task.plan (midOn g (Aim.bare World.ideal)) x (w.noised (mixed w.Pending n J), s)) FM =
      avg (w.ahead s.1.takes x) fun y => avg (MoveOutcome.rest (w.noised (mixed w.Pending n J)) (midOn g (Aim.bare World.ideal)) s
        (y.put (w.noised (mixed w.Pending n J)).committed)) FM :=
    (congrArg (avg · FM) ((step_parts (wide_mid g) x _ s).trans (congrArg (PMF.bind · _) (ahead_put w _ x _)))).trans
      ((Up.mean_bind ..).trans (Up.mean_map ..))
  refine ((congrArg (avg · FL) (step_parts (wide_left g) x w s)).trans (Up.mean_bind ..)).trans_le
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
    have e : (laterOn G g midHooks).after y s = (laterOn G g (idealHooks fun _ => drawWideMask)).after y s :=
      congrArg (fun p => (fixed g p).map _) (answer_wide midWide (fun _ => drawWideMask) y s.1)
    refine (Up.mean_map ..).trans_le (le_of_le_of_eq (Up.mean_mono _ fun r _ => H _ w r.2 J hw) ((Up.mean_mul ..).trans
      (congrArg _ ((Up.mean_comm ..).trans (Up.mean_congr _ fun n _ => ?_)))))
    exact ((Up.mean_map ..).trans (congrArg (avg · _) e)).symm
  | pass w' a κ f =>
    obtain ⟨I, h⟩ := facts
    refine (wide_pass g fronts hG H hw h f s J).trans_eq (congrArg _ (Up.mean_congr _ fun n _ => ?_))
    simp only [MoveOutcome.put, World.noised, h.grows.passed]

theorem wides_of (keeps : Keeps) (planned : Planned) : Wides := by
  intro G α g pay A s hG
  have all : Carries (fun r : Unit × World G × State G × Bool => val (step Task.plan (bareMode g)) (fun a z => pay a z.2) A r.2)
      fun r => val (step Task.plan (midOn g (Aim.bare World.ideal))) (fun a z => pay a z.2) A r.2 := by
    induction A with
    | ret a =>
      intro _ w s J _
      refine (val_ret ..).trans_le (le_of_le_of_eq (le_mul_of_one_le_left' (one_le_pow₀ one_le_factor))
        (congrArg _ ((Up.mean_const (wideTable G) (pay a s)).symm.trans (Up.mean_congr _ fun n _ => (val_ret
          (step Task.plan (midOn g (Aim.bare World.ideal))) (fun a z => pay a z.2) a (w.noised (mixed w.Pending n J), s)).symm))))
    | draw q k ih =>
      intro r w s J hw
      exact (val_draw ..).trans_le (le_of_le_of_eq (Up.mean_mono _ fun b _ => ih b r w s J hw) ((Up.mean_mul ..).trans
        (congrArg _ ((Up.mean_comm ..).trans (Up.mean_congr _ fun n _ => (val_draw ..).symm)))))
    | ask x k ih =>
      intro r w s J hw
      exact (val_ask ..).trans_le (le_of_le_of_eq (wides_step g (fronts_of keeps planned) hG
        (FL := fun r => val _ _ (k r.1) r.2) (FM := fun r => val _ _ (k r.1) r.2)
        (fun r w s J hw => ih r () w s J hw) hw s J) (congrArg _ (Up.mean_congr _ fun n _ => (val_ask ..).symm)))
  refine (all () World.empty s 0 (keeps G _ hG (planned G hG)).1).trans_eq ?_
  rw [← factor_eq]
  exact congrArg _ (Up.mean_const (wideTable G) (worth Task.plan (midOn g (Aim.bare World.ideal)) pay A s))
end MoulinHelped.Adaptive
