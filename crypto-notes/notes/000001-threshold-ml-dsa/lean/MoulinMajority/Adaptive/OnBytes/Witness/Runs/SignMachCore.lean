import MoulinMajority.Adaptive.OnBytes.Witness.Runs.SignPlan
import MoulinMajority.Adaptive.OnBytes.Witness.Run.MachArc
import MoulinMajority.Adaptive.Witness.Same
/-! # The steps on bytes with a log of openings -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Witness.Runs.Sign
open Classical Finset Function Shared.Games Common Moulin.Proof
open MoulinMajority.Adaptive.Witness (three three_members spent Blind)
open MoulinMajority.ByteMove.Run (Tri Sit Streams Plain side namedOf drawnOf Nice)
open MoulinMajority.Adaptive.OnBytes.Witness.Run
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Adaptive.Witness (blind_settle blind_pre blind_takes sign_open)
section
variable {G : Setup} [Bad]
theorem blind_enterW (v : Vals) (e : Entry G) : Blind (State.enter (η₁ v) e) := fun n s => by
  simp only [State.enter]
  split <;> rw [_root_.map_bind] <;> exact bind_congr fun r => by
    rw [Run.settle_wide, Run.settle_wide]; exact blind_settle _ _ n { s with runs := s.runs ++ [_] }
theorem blind_commitW (v : Vals) (w : World G) (a κ) : Blind (World.commit w (mode (η₁ v) fun _ _ _ => pure 0) a κ) := by
  unfold World.commit
  cases a.transcript.sid with
  | none => exact .pure _
  | some I =>
    simp only [Option.elim]
    split
    · exact .bind (.pure _) fun w => .map _ (blind_enterW _ _)
    · exact .bind (.map _ fun _ _ => rfl) fun w => .map _ (blind_enterW _ _)
theorem blind_preW (v : Vals) (w : World G) (c a) (p : PreCommit G (PrepResult G)) : Blind (World.settle w (mode (η₁ v) fun _ _ _ => pure 0) c a p) := by
  cases p with
  | send s k => exact .pure _
  | done κ => exact blind_commitW _ _ _ _
  | fail => exact .pure _
  | ask x k => exact x.elim
theorem blind_early (c r p d v) (w : World G) (s : State G) (n : ℕ) :
    replyEarly c r p d v w (spent n s) = (fun y => (y.1, y.2.1, spent n y.2.2)) <$> replyEarly c r p d v w s := by
  simp only [replyEarly]
  cases w.runs[c]? with
  | none => rfl
  | some a =>
    dsimp only
    rcases a.heard r p with _ | x | k
    · rfl
    · rfl
    · dsimp only
      rw [Functor.map_map]
      exact (congrArg _ (blind_preW v w c _ k n s)).trans (Functor.map_map _ _ _)
theorem blind_late (c r p) : Blind (replyLate (G := G) c r p) := fun n s => by
  simp only [replyLate, show (spent n s).runs = s.runs from rfl]
  cases s.runs[c]? with
  | none => rfl
  | some a =>
    dsimp only
    rcases a.heard r p with _ | x | k
    · rfl
    · rfl
    · exact blind_settle _ _ n { s with runs := _ }
theorem blind_begin (j t) (w : World G) : Blind (begin μ₁ j t w) := by
  simp only [begin]
  refine .bind (blind_takes _ _) fun b => ?_
  split
  · exact blind_pre _ _ _ _
  · exact .pure _
omit [Bad] in
theorem blind_open (c ts msg) : Blind (State.open (G := G) realHooks c ts msg) := fun n s => by
  simp only [State.open, show (spent n s).runs = s.runs from rfl]
  cases s.runs[c]? with
  | none => rfl
  | some a =>
    dsimp only
    rcases a.result with _ | _ | pool
    · rfl
    · rfl
    · dsimp only
      split_ifs
      · rw [Functor.map_map]
        exact (congrArg _ (blind_settle _ _ n { s with runs := _ })).trans (Functor.map_map _ _ _)
      · rfl
theorem open_of (g : MoulinMajority.Oracles) (c ts msg) (s s' : State G) (b) (u : (Response.sent b, s') ∈ (fixed g (State.answer realHooks (.sign c ts msg) s)).support) :
    ∃ op, ((Response.sent b, op), spent 0 s') ∈ (fixed g (State.open realHooks c ts msg (spent 0 s))).support := by
  by_cases h : ∀ a ∈ s.runs[c]?, s.attemptsSpent + (if a.transcript.task.IsLeader a.party then ts.length else 0) ≤ G.maxAttempts
  · have e := sign_open c ts msg s s.attemptsSpent h
    rw [show spent s.attemptsSpent s = s from rfl] at e
    rw [e, fixed_map] at u
    obtain ⟨⟨⟨y, op⟩, x⟩, m, e'⟩ := (PMF.mem_support_map_iff _ _ _).1 u
    cases e'
    rw [blind_open c ts msg 0 s, fixed_map]
    exact ⟨op, (PMF.mem_support_map_iff _ _ _).2 ⟨_, m, rfl⟩⟩
  · push Not at h
    obtain ⟨a, ha, h⟩ := h
    have e : State.answer realHooks (.sign c ts msg) s = pure (.quiet, s) := by
      simp only [State.answer, Option.mem_def.1 ha]
      rcases a.result with _ | _ | pool
      · rfl
      · rfl
      · dsimp only
        rw [if_neg fun v => absurd v.2.2.2 (not_le.2 h)]
    rw [e] at u
    cases (PMF.mem_support_pure_iff _ _).1 u
end
abbrev Opened := List (Party three × Task three × ℕ)
/-- The steps with falls beside a state of the static steps. -/
def stand (z : MoulinMajority.GameState Tri) (op : Opened) : Stand three :=
  ⟨[], MoulinMajority.World.up (G := three) (C := ∅) z.1, spent 0 (MoulinMajority.State.up (G := three) (C := ∅) z.2), op⟩
variable {S : Streams} {g : MoulinMajority.Oracles} {h : Bytes → Dig} (lo : (Lows kit).σ) (z₀ z₁ : MoulinMajority.GameState Tri) (op : Opened)
theorem none_fell : @Setup.corrupt (Bad.of (stand z₀ op).fallen) three = ∅ := corrupt_copy _
theorem early_at {c r p d v y} (u : (y, z₁) ∈ (fixed g ((MoulinMajority.StepCall.reply c r p d v).answer z₀)).support) :
    VWalk kit (machTab S g h) (stand z₀ op, lo) (bare (.reply c (upB (G := three) r) (upP (G := three) p) d v)) (upR (G := three) y) (stand z₁ op, lo) := by
  refine vwalk_ask kit _ (y := .inl _) (st' := (stand z₁ op, lo)) (lowH_bare_point kit _ _ _ lo _ _ ?_) (vwalk_ret kit _ _ _)
  let _ := Bad.of (stand z₀ op).fallen
  show _ ∈ (fixed g (_ <$> replyEarly _ _ _ _ _ (MoulinMajority.World.up (G := three) (C := ∅) z₀.1) (spent 0 (MoulinMajority.State.up (G := three) (C := ∅) z₀.2)))).support
  rw [blind_early, fixed_map, fixed_map, (like_early (none_fell z₀ op) c r p d v z₀).fixed g, PMF.map_comp, PMF.map_comp]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, u, rfl⟩
theorem late_at {c r p y} (u : (y, z₁) ∈ (fixed g ((MoulinMajority.StepCall.next c r p).answer z₀)).support) :
    VWalk kit (machTab S g h) (stand z₀ op, lo) (bare (.next c (upB (G := three) r) (upP (G := three) p))) (upR (G := three) y) (stand z₁ op, lo) := by
  refine vwalk_ask kit _ (y := .inl _) (st' := (stand z₁ op, lo)) (lowH_bare_point kit _ _ _ lo _ _ ?_) (vwalk_ret kit _ _ _)
  let _ := Bad.of (stand z₀ op).fallen
  have a := (like_late (none_fell z₀ op) c r p z₀).fixed g
  rw [fixed_map] at a
  obtain ⟨x, m, e⟩ := (PMF.mem_support_map_iff _ _ _).1 (a.symm ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨_, u, rfl⟩ : _ ∈ (PMF.map _ _).support)
  show _ ∈ (fixed g (_ <$> replyLate _ _ _ (spent 0 (MoulinMajority.State.up (G := three) (C := ∅) z₀.2)))).support
  rw [blind_late, fixed_map, fixed_map, PMF.map_comp]
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨x, m, ?_⟩
  simp only [upGame, Prod.mk.injEq] at e
  simp only [stand, comp, e.1, e.2.1, e.2.2]
theorem move_point {x : Move three} {y y' : Stand three} {b : x.Reply} (u : (b, y') ∈ (fixed g (StepCall.answer (.move x) y)).support) :
    VWalk kit (machTab S g h) (y, lo) (bare (.move x)) b (y', lo) :=
  vwalk_ask kit _ (y := .inl (.move x)) (st' := (y', lo)) (lowH_bare_point kit _ (.move x) y lo _ _ u) (vwalk_ret kit _ _ _)
theorem start_point {j : Party three} {t : Task three} {y y' : Stand three} {b : Message three}
    (u : (Response.sent b, y') ∈ (fixed g (StepCall.answer (.move (.start j t)) y)).support) :
    VWalk kit (machTab S g h) (y, lo) (bare (.move (.start j t))) (.sent b) (y', lo) := move_point (x := .start j t) lo u
theorem start_spent {G : Setup} {j : Party G} {t : Task G} {w w' : World G} {s s' : State G} {y : Response G} (o)
    (a : letI := Bad.of (G := G) ∅; ((y, w'), s') ∈ (fixed g ((begin μ₁ j t w).run s)).support) :
    (y, (⟨[], w', spent 0 s', o⟩ : Stand G)) ∈ (fixed g (StepCall.answer (.move (.start j t)) ⟨[], w, spent 0 s, o⟩)).support := by
  let _ := Bad.of (G := G) ∅
  show _ ∈ (fixed g (_ <$> (begin μ₁ j t w).run (spent 0 s))).support
  rw [show (begin μ₁ j t w).run (spent 0 s) = _ from blind_begin j t w 0 s, fixed_map, fixed_map, PMF.map_comp]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, a, rfl⟩
theorem start_at {j t b} (u : MoulinMajority.Approvals.Does g (.start j t) z₀ (.sent b) z₁) :
    VWalk kit (machTab S g h) (stand z₀ op, lo) (bare (.move (.start j (Runs.upT (G := three) t)))) (.sent (Runs.upM (G := three) b)) (stand z₁ op, lo) :=
  start_point lo (start_spent op (@like_start three ∅ (Bad.of (G := three) ∅) (corrupt_copy _) j t z₀.1 z₀.2 g b z₁ u))
theorem sign_at {e ts m b} (u : MoulinMajority.Approvals.Does g (.online (.sign e ts m)) z₀ (.sent b) z₁) : ∃ op',
    VWalk kit (machTab S g h) (stand z₀ op, lo) (bare (.move (.online (.sign e ts m)))) (.sent (upM (G := three) b)) (stand z₁ op', lo) := by
  let _ := Bad.of (stand z₀ op).fallen
  have u' : (MoulinMajority.Response.sent b, z₁) ∈ (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> ((fun r => ((r.1, z₀.1), r.2)) <$>
      MoulinMajority.State.answer MoulinMajority.realHooks (.sign e ts m) z₀.2))).support := u
  rw [fixed_map, fixed_map, PMF.map_comp] at u'
  obtain ⟨⟨y, s'⟩, m', e'⟩ := (PMF.mem_support_map_iff _ _ _).1 u'
  cases e'
  have a := (up_online (none_fell z₀ op) z₀.2 (.sign e ts m)).fixed g
  obtain ⟨x, w⟩ := open_of (G := three) g e ts m (MoulinMajority.State.up (G := three) (C := ∅) z₀.2) (MoulinMajority.State.up (G := three) (C := ∅) s') (upM (G := three) b)
    (by erw [a]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, m', rfl⟩)
  refine ⟨op ++ x, vwalk_ask kit _ (y := .inl _) (st' := (stand (z₀.1, s') (op ++ x), lo)) (lowH_bare_point kit _ _ _ lo _ _ ?_) (vwalk_ret kit _ _ _)⟩
  show _ ∈ (fixed g (_ <$> State.open realHooks e ts m (spent 0 (MoulinMajority.State.up (G := three) (C := ∅) z₀.2)))).support
  rw [fixed_map]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, w, rfl⟩
end MoulinMajority.Adaptive.OnBytes.Witness.Runs.Sign
