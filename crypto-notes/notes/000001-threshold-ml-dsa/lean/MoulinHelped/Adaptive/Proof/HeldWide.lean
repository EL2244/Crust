import MoulinHelped.Adaptive.Proof.HeldWideEnter
import MoulinHelped.Adaptive.Static.Proof.Invariants.All
import MoulinHelped.Adaptive.Static.Proof.Programs.All
/-! # Built wide masks against exact Gaussians, in the game with a buffer -/
open Common.Hop
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Check (factor one_le_factor)
open scoped ENNReal
variable {G : Setup} (g : Oracles) {w w' : World G} {h : Held G} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G} {tk : Task G → Party G → Bool}

theorem held_left : (heldBare (G := G) g).Plain := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem held_mid (aim : Aim G) : (heldMid g aim).Plain := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
def Held.mark (h : Held G) (b : Bool) : Held G := { h with lost := h.lost || b }
/-- The first commit reads nothing of the later state. -/
theorem held_first (w : World G) (a : PrepRun G) (κ : PrepResult G) : ∃ (p : PMF (Party G → OutputShares)) (b : Bool),
    (∀ h : Held G, (heldBare g).firstCommit w a κ h = p.map (·, h.mark b)) ∧ ∀ q (h : Held G),
      (heldMid g (Aim.unguarded World.ideal)).firstCommit { w with committed := q } a κ h =
        p.bind fun v => idealWide.map fun u => (v + widened a.transcript.task (wideVals u), h.mark b) := by
  obtain ⟨p, b, e⟩ : ∃ (p : PMF (Party G → OutputShares)) (b : Bool), ∀ wide (h : Held G),
      (mode' Task.plan (heldOn G g wide State.ideal) true (Aim.unguarded World.ideal) G.maxRuns).firstCommit w a κ h = p.map (·, h.mark b) := by
    have no (h : Held G) : h.mark false = h := by simp only [Held.mark, Bool.or_false]
    by_cases hs : w.Sound Task.plan a.transcript
    · by_cases hn : ∃ n ∈ w.index a.transcript, n < G.maxRuns
      · exact ⟨_, false, fun wide h => by simp only [mode', hs, hn, not_true, and_false, if_false, if_true, no]; rfl⟩
      · exact ⟨PMF.pure 0, false, fun wide h => by simp only [mode', hs, hn, not_true, and_false, if_false, no, PMF.pure_map]; rfl⟩
    · exact ⟨PMF.pure 0, true, fun wide h => by
        simp only [mode', hs, not_false_iff, and_self, if_true, PMF.pure_map, Held.mark, Bool.or_true]; rfl⟩
  refine ⟨p, b, e _, fun q h => ?_⟩
  refine (laws_bind (U := heldOn G g midWide State.ideal) _ _ h).trans ?_
  rw [show (mode' Task.plan (heldOn G g midWide State.ideal) true (Aim.unguarded World.ideal) G.maxRuns).firstCommit { w with committed := q } a κ h = _ from e midWide h]
  refine (PMF.bind_map _ _ _).trans ?_
  congr 1; funext v
  refine (laws_bind (U := heldOn G g midWide State.ideal) _ _ _).trans ((PMF.bind_map _ _ _).trans ?_)
  congr 1; funext u
  refine congrArg (fun x => PMF.pure (v + x, h.mark b)) (funext fun j => congrArg _ ?_)
  generalize a.transcript.task = t
  cases t <;> simp [Task.Heads, Task.cap]

variable {x : Move G} {FL FM : x.Reply × World G × Held G → ℝ≥0∞}
theorem held_pass (hG : G.Ok) (H : Lifts FL FM) (fit : h.Fits w) (pass : w.Passing tk w' a κ I) (f : Response G → x.Reply) (J : ℕ → Vals) :
    avg (MoveOutcome.rest w (heldBare g) h (.pass w' a κ f)) FL ≤ factor ^ (G.maxKeys - w.keyed + h.waiting) * avg (wideTable G) fun n =>
      avg (MoveOutcome.rest (w.noised (mixed h.Waits n J)) (heldMid g (Aim.unguarded World.ideal)) (h.noised (mixed h.Waits n J))
        (.pass (w'.noised (mixed h.Waits n J)) a κ f)) FM := by
  have hp := pass.grows.passed
  have cost (w₁ : World G) (e : w₁.keyed = w'.keyed) (sane : w₁.Sane Task.plan) : G.maxKeys - w.keyed + h.waiting =
      G.maxKeys - w₁.keyed + (h.waiting + if a.transcript.task.Heads a.party then 1 else 0) := by
    have h1 := (fronts_of keeps planned G w₁ (fun _ _ => true) .look hG sane).1
    have h2 : w'.keyed = w.keyed + if a.transcript.task.Heads a.party then 1 else 0 := by
      rw [pass.keyed]; generalize a.transcript.task = t; cases t <;> simp [Task.Heads, Task.cap]
    omega
  have sane := pass.sane
  have enter (wide) (e : Entry G) (h : Held G) (F : Response G × Held G → ℝ≥0∞) :
      avg ((heldOn G g wide State.ideal).enter e h) F = F (.quiet, h.push e.trim) := Up.mean_pure ..
  refine (mean_pass (heldBare g) w h f pass.run.2.2 FL).trans_le (le_of_le_of_eq ?_
    (congrArg _ (Up.mean_congr _ fun n _ => (mean_pass (heldMid g (Aim.unguarded World.ideal)) _ _ f pass.run.2.2 FM).symm)))
  simp only [noised_look]
  rw [← hp] at sane
  split_ifs at sane ⊢ with hl
  · rw [cost w' rfl sane]
    refine (enter ..).trans_le (le_of_le_of_eq ?_ (congrArg _ (Up.mean_congr _ fun n _ => (enter ..).symm)))
    exact buffer_le H _ sane pass.run.1 pass.run.2.1 pass.run.2.2 fit (fun _ _ hy => hp ▸ hy) pass.grows.entered pass.fresh.1 J
  · obtain ⟨p, b, e₁, e₂⟩ := held_first g w' a κ
    refine ((congrArg (avg · _) (e₁ h)).trans (Up.mean_map ..)).trans_le ?_
    refine le_of_le_of_eq ?_ (congrArg _ (Up.mean_congr _ fun n _ => ((congrArg (avg · _) (e₂ _ _)).trans
      ((Up.mean_bind ..).trans (Up.mean_congr _ fun r _ => (Up.mean_map ..).trans (Up.mean_congr _ fun u _ => enter ..)))).symm))
    refine le_of_le_of_eq ?_ ((Up.mean_mul ..).trans (congrArg _ (Up.mean_comm ..)))
    refine Up.mean_mono _ fun v _ => (enter ..).trans_le ?_
    have sw := sane v
    have lt : w.committed.length < G.maxRuns := by
      have := passed_le sw
      simp only [World.with, List.length_append, List.length_singleton, hp] at this
      omega
    rw [cost (w'.with I v) rfl sw]
    refine (buffer_le (h := h.mark b) H _ sw pass.run.1 pass.run.2.1 pass.run.2.2 ⟨fit.used, fit.known, fit.once⟩ (fun no y hy => ?_)
      pass.grows.entered pass.fresh.1 J).trans_eq (congrArg _ ?_)
    · rwa [World.with, hp, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1]
    · refine (table_update lt _).trans ((Up.mean_comm ..).trans ?_)
      refine Up.mean_congr _ fun n _ => Up.mean_congr _ fun u _ => ?_
      have e : mixed (h.mark b).Waits (update n ⟨_, lt⟩ u) J = update (mixed h.Waits n J) w'.committed.length (wideVals u) := funext fun no => by
        show mixed h.Waits _ J no = _
        by_cases hn : no = w.committed.length
        · subst hn; simp [mixed, nth_update, hp, fit.waits]
        · simp [mixed, nth_update, hp, hn]
      have e' : (h.mark b).noised (update (mixed h.Waits n J) w'.committed.length (wideVals u)) = (h.noised (mixed h.Waits n J)).mark b :=
        held_congr (h := h.mark b) fun y hy hh => update_of_ne (hp ▸ (fit.lt hy hh).ne) ..
      rw [e, e', ← noised_with, front_task pass.run.2.2]
      rfl

theorem held_step (hG : G.Ok) (H : Lifts FL FM) (hw : w.Sane Task.plan) (fit : h.Fits w) (J : ℕ → Vals) :
    avg (step Task.plan (heldBare g) x (w, h)) FL ≤ factor ^ (G.maxKeys - w.keyed + h.waiting) * avg (wideTable G) fun n =>
      avg (step Task.plan (heldMid g (Aim.unguarded World.ideal)) x (w.noised (mixed h.Waits n J), h.noised (mixed h.Waits n J))) FM := by
  have right (n : Wides.Table G) : avg (step Task.plan (heldMid g (Aim.unguarded World.ideal)) x (w.noised (mixed h.Waits n J), h.noised (mixed h.Waits n J))) FM =
      avg (w.ahead h.s.takes x) fun y => avg (MoveOutcome.rest (w.noised (mixed h.Waits n J)) (heldMid g (Aim.unguarded World.ideal))
        (h.noised (mixed h.Waits n J)) (y.put (w.noised (mixed h.Waits n J)).committed)) FM :=
    (congrArg (avg · FM) ((step_parts (held_mid g _) x _ _).trans (congrArg (PMF.bind · _) (ahead_put w _ x _)))).trans
      ((Up.mean_bind ..).trans (Up.mean_map ..))
  refine ((congrArg (avg · FL) (step_parts (held_left g) x w h)).trans (Up.mean_bind ..)).trans_le
    (le_of_le_of_eq ?_ ((Up.mean_mul ..).trans (congrArg _ ((Up.mean_comm ..).trans (Up.mean_congr _ fun n _ => (right n).symm)))))
  refine Up.mean_mono _ fun y hy => ?_
  have facts := (fronts_of keeps planned G w _ x hG hw).2 y hy
  cases y with
  | said r w' =>
    obtain ⟨sane, goes, keyed, -⟩ := facts
    refine (Up.mean_pure ..).trans_le ((H r w' h J sane (fit.grow (fun _ _ hy => goes.passed ▸ hy) goes.entered)).trans_eq ?_)
    rw [keyed]
    refine congrArg _ (Up.mean_congr _ fun n _ => Eq.trans ?_ (Up.mean_pure ..).symm)
    simp only [World.noised, goes.passed]
    rfl
  | late y f =>
    exact (Up.mean_map ..).trans_le (le_of_le_of_eq (release_le g H f hw fit J)
      (congrArg _ (Up.mean_congr _ fun n _ => (Up.mean_map ..).symm)))
  | pass w' a κ f =>
    obtain ⟨I, pass⟩ := facts
    refine (held_pass g hG H fit pass f J).trans_eq (congrArg _ (Up.mean_congr _ fun n _ => ?_))
    simp only [MoveOutcome.put, World.noised, pass.grows.passed]

theorem widesHeld : WidesHeld := by
  intro G g A hG
  have all : Lifts (fun r : Unit × World G × Held G => val (step Task.plan (heldBare g)) (fun a z => heldPay g a z.2) A r.2)
      fun r => val (step Task.plan (heldMid g (Aim.unguarded World.ideal))) (fun a z => heldPay g a z.2) A r.2 := by
    induction A with
    | ret a =>
      intro _ w h J _ _
      refine (val_ret ..).trans_le (le_of_le_of_eq (le_mul_of_one_le_left' (one_le_pow₀ one_le_factor))
        (congrArg _ ((Up.mean_const (wideTable G) (heldPay (wide := fun _ => drawWideMask) (pad := State.ideal) g a h)).symm.trans (Up.mean_congr _ fun n _ => (val_ret
          (step Task.plan (heldMid g (Aim.unguarded World.ideal))) (fun a z => heldPay g a z.2) a
          (w.noised (mixed h.Waits n J), h.noised (mixed h.Waits n J))).symm))))
    | draw q k ih =>
      intro r w h J hw fit
      exact (val_draw ..).trans_le (le_of_le_of_eq (Up.mean_mono _ fun b _ => ih b r w h J hw fit) ((Up.mean_mul ..).trans
        (congrArg _ ((Up.mean_comm ..).trans (Up.mean_congr _ fun n _ => (val_draw ..).symm)))))
    | ask x k ih =>
      intro r w h J hw fit
      exact (val_ask ..).trans_le (le_of_le_of_eq (held_step g hG
        (FL := fun r => val _ _ (k r.1) r.2) (FM := fun r => val _ _ (k r.1) r.2)
        (fun r w h J hw fit => ih r () w h J hw fit) hw fit J) (congrArg _ (Up.mean_congr _ fun n _ => (val_ask ..).symm)))
  refine (all () World.empty Held.init 0 (keeps G _ hG (planned G hG)).1
    ⟨fun _ t => (List.not_mem_nil t).elim, fun _ t => (List.not_mem_nil t).elim, fun _ _ _ _ t => by cases t⟩).trans_eq ?_
  rw [← factor_eq]
  exact congrArg _ (Up.mean_const (wideTable G) (worth Task.plan (heldMid g (Aim.unguarded World.ideal)) (heldPay g) A Held.init))
end MoulinHelped.Adaptive
