import MoulinMajority.Adaptive.OnBytes.Witness.Runs.HandMachSec
import MoulinMajority.Adaptive.OnBytes.Witness.Run.MachCore
import MoulinMajority.Adaptive.Witness.Same
/-! # The steps at this table, with the log of openings and any count of attempts -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Witness.Runs.Hand
open Classical Finset Function Shared.Games Common Moulin.Proof
open Moulin.Proof.Box (Ora X)
open MoulinMajority.ByteMove.Hand (Tri Sit Streams)
open MoulinMajority.Adaptive.OnBytes.Witness.Run (η₁ like_early like_late like_start)
open MoulinMajority.Adaptive.Witness (spent Blind blind_settle blind_pre blind_takes sign_open counted)
section
variable {G : Setup} [Bad]
theorem blind_enter' (v : Vals) (e : Entry G) : Blind (State.enter (η₁ v) e) := fun n s => by
  simp only [State.enter]
  split <;> rw [_root_.map_bind] <;> exact bind_congr fun r => by
    rw [Run.settle_wide, Run.settle_wide]; exact blind_settle _ _ n { s with runs := s.runs ++ [_] }
theorem blind_commit' (v : Vals) (w : World G) (a κ) : Blind (World.commit w (mode (η₁ v) fun _ _ _ => pure 0) a κ) := by
  unfold World.commit
  cases a.transcript.sid with
  | none => exact .pure _
  | some I =>
    simp only [Option.elim]
    split
    · exact .bind (.pure _) fun w => .map _ (blind_enter' v _)
    · exact .bind (.map _ fun _ _ => rfl) fun w => .map _ (blind_enter' v _)
theorem blind_pre' (v : Vals) (w : World G) (c a) (p : PreCommit G (PrepResult G)) : Blind (World.settle w (mode (η₁ v) fun _ _ _ => pure 0) c a p) := by
  cases p with
  | send s k => exact .pure _
  | fail => exact .pure _
  | ask x k => exact x.elim
  | done κ => exact blind_commit' _ _ _ _
theorem early_spent (c r p d v) (w : World G) (n s) :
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
      refine (congrArg (_ <$> ·) (blind_pre' v w c _ k n s)).trans ?_
      simp only [Functor.map_map]; rfl
theorem late_spent (c r p) (n) (s : State G) : replyLate c r p (spent n s) = (fun y => (y.1, spent n y.2)) <$> replyLate c r p s := by
  simp only [replyLate, show (spent n s).runs = s.runs from rfl]
  cases s.runs[c]? with
  | none => rfl
  | some a =>
    dsimp only
    rcases a.heard r p with _ | x | k
    · rfl
    · rfl
    · exact blind_settle _ _ n { s with runs := _ }
theorem begin_spent (j t) (w : World G) : Blind (begin μ₁ j t w) := by
  unfold begin
  refine .bind (blind_takes t j) fun b => ?_
  split
  exacts [blind_pre _ _ _ _, .pure _]
end
variable {S : Streams} {g : MoulinMajority.Oracles} {h : Bytes → Dig} (lo : (Lows kit).σ) (z₀ z₁ : MoulinMajority.GameState Tri) (n : ℕ) (o : List (Party six × Task six × ℕ))
/-- The steps with falls at a state of the static steps. -/
def standAt (z : MoulinMajority.GameState Tri) (n : ℕ) (o : List (Party six × Task six × ℕ)) : Stand six :=
  ⟨[], MoulinMajority.World.up (G := six) (C := ∅) z.1, spent n (MoulinMajority.State.up (G := six) (C := ∅) z.2), o⟩
theorem corrupt_none : @Setup.corrupt (Bad.of (standAt z₀ n o).fallen) six = ∅ := corrupt_copy _
theorem bare_early {c r p d v y} (u : (y, z₁) ∈ (fixed g ((MoulinMajority.StepCall.reply c r p d v).answer z₀)).support) :
    VWalk kit (machTab S g h) (standAt z₀ n o, lo) (bare (.reply c (upB r) (upP p) d v)) (upR y) (standAt z₁ n o, lo) := by
  refine vwalk_ask kit _ (y := .inl _) (st' := (standAt z₁ n o, lo)) (lowH_bare_point kit _ _ _ lo _ _ ?_) (vwalk_ret kit _ _ _)
  let _ := Bad.of (standAt z₀ n o).fallen
  show _ ∈ (fixed g (_ <$> replyEarly _ _ _ _ _ (MoulinMajority.World.up (G := six) (C := ∅) z₀.1) (spent n (MoulinMajority.State.up (G := six) (C := ∅) z₀.2)))).support
  rw [early_spent, fixed_map, fixed_map, (like_early (G := six) (corrupt_none z₀ n o) c r p d v z₀).fixed g, PMF.map_comp, PMF.map_comp]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, u, rfl⟩
theorem bare_late {c r p y} (u : (y, z₁) ∈ (fixed g ((MoulinMajority.StepCall.next c r p).answer z₀)).support) :
    VWalk kit (machTab S g h) (standAt z₀ n o, lo) (bare (.next c (upB r) (upP p))) (upR y) (standAt z₁ n o, lo) := by
  refine vwalk_ask kit _ (y := .inl _) (st' := (standAt z₁ n o, lo)) (lowH_bare_point kit _ _ _ lo _ _ ?_) (vwalk_ret kit _ _ _)
  let _ := Bad.of (standAt z₀ n o).fallen
  have a := (like_late (G := six) (corrupt_none z₀ n o) c r p z₀).fixed g
  rw [fixed_map] at a
  obtain ⟨x, m, e⟩ := (PMF.mem_support_map_iff _ _ _).1 (a.symm ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨_, u, rfl⟩ : _ ∈ (PMF.map _ _).support)
  show _ ∈ (fixed g (_ <$> replyLate _ _ _ (spent n (MoulinMajority.State.up (G := six) (C := ∅) z₀.2)))).support
  rw [late_spent, fixed_map, fixed_map, PMF.map_comp]
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨x, m, ?_⟩
  simp only [upGame, Prod.mk.injEq] at e
  simp only [standAt, comp, e.1, e.2.1, e.2.2]
theorem start_spent {G : Setup} [Bad] {j : Party G} {t : Task G} {w : World G} {s : State G} {y} (n) (u : y ∈ (fixed g ((begin μ₁ j t w).run s)).support) :
    (y.1, spent n y.2) ∈ (fixed g ((begin μ₁ j t w).run (spent n s))).support := by
  have e : (begin μ₁ j t w).run (spent n s) = (fun r => (r.1, spent n r.2)) <$> (begin μ₁ j t w).run s := begin_spent j t w n s
  rw [e, fixed_map]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨y, u, rfl⟩
theorem answer_begin {G : Setup} (j : Party G) (t : Task G) (z : Stand G) : StepCall.answer (.move (.start j t)) z = letI := Bad.of z.fallen
    (fun r => (r.1.1, { z with w := r.1.2, s := r.2 })) <$> (begin μ₁ j t z.w).run z.s := rfl
theorem begin_mem {G : Setup} {j : Party G} {t : Task G} (z : Stand G) {y : Response G} {w s}
    (u : letI := Bad.of z.fallen; ((y, w), s) ∈ (fixed g ((begin μ₁ j t z.w).run z.s)).support) :
    (y, { z with w := w, s := s }) ∈ (fixed g (StepCall.answer (.move (.start j t)) z)).support := by
  rw [answer_begin]
  erw [fixed_map]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, u, rfl⟩
theorem bare_start {j t b} (u : MoulinMajority.Approvals.Does g (.start j t) z₀ (.sent b) z₁) :
    VWalk kit (machTab S g h) (standAt z₀ n o, lo) (bare (.move (.start j (upT t)))) (.sent (upM b)) (standAt z₁ n o, lo) := by
  refine vwalk_ask kit _ (y := .inl _) (st' := (standAt z₁ n o, lo)) (lowH_bare_point kit _ _ _ lo _ _ ?_) (vwalk_ret kit _ _ _)
  let _ := Bad.of (standAt z₀ n o).fallen
  exact begin_mem (G := six) (standAt z₀ n o) (start_spent n (like_start (G := six) (corrupt_none z₀ n o) j t z₀.1 z₀.2 g u))
theorem start_keeps {j t b} (d : MoulinMajority.Approvals.Does g (.start j t) z₀ (.sent b) z₁) : z₁.2 = z₀.2 := by
  obtain ⟨w, s⟩ := z₀
  unfold MoulinMajority.Approvals.Does at d
  obtain ⟨k, e⟩ : ∃ k, t.plan.party t j = .send {} k := ⟨_, rfl⟩
  change _ ∈ (fixed g (_ <$> (if _ then _ else _ : StateT (MoulinMajority.State Tri) X _) s)).support at d
  split_ifs at d
  · rw [e] at d
    exact congrArg (·.2.2) ((PMF.mem_support_pure_iff _ _).1 d)
  · cases (PMF.mem_support_pure_iff _ _).1 d
theorem bare_sign {e ts m b} (u : MoulinMajority.Approvals.Does g (.online (.sign e ts m)) z₀ (.sent b) z₁) : ∃ n' o',
    VWalk kit (machTab S g h) (standAt z₀ n o, lo) (bare (.move (.online (.sign e ts m)))) (.sent (upM b)) (standAt z₁ n' o', lo) := by
  let _ := Bad.of (standAt z₀ n o).fallen
  obtain ⟨w, s⟩ := z₀
  unfold MoulinMajority.Approvals.Does at u
  have e' : MoulinMajority.host μ₀ (.online (.sign e ts m)) (w, s) =
      (fun r => (r.1, w, r.2)) <$> MoulinMajority.State.answer (G := S0 six) MoulinMajority.realHooks (.sign e ts m) s := by
    show _ <$> (_ <$> _) = _
    rw [Functor.map_map]; rfl
  erw [e', fixed_map] at u
  obtain ⟨⟨y, s'⟩, hm, q⟩ := (PMF.mem_support_map_iff _ _ _).1 u
  cases q
  let S₀ : State six := MoulinMajority.State.up (G := six) (C := ∅) s
  have a : (Response.sent (upM b), MoulinMajority.State.up (G := six) (C := ∅) s') ∈ (fixed g (State.answer realHooks (.sign e ts m) S₀)).support := by
    erw [(up_online (G := six) (corrupt_none (w, s) n o) s (.sign e ts m)).fixed g]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, hm, rfl⟩
  have cap : ∀ x ∈ (spent n S₀).runs[e]?, S₀.attemptsSpent + (if x.transcript.task.IsLeader x.party then ts.length else 0) ≤ six.maxAttempts := by
    intro x hx
    by_contra c
    have hx' : S₀.runs[e]? = some x := hx
    simp only [State.answer, hx'] at a
    split at a
    · rw [if_neg fun v => c v.2.2.2] at a; cases (PMF.mem_support_pure_iff _ _).1 a
    · cases (PMF.mem_support_pure_iff _ _).1 a
  have so := sign_open e ts m (spent n S₀) S₀.attemptsSpent cap
  rw [show spent S₀.attemptsSpent (spent n S₀) = S₀ from rfl] at so
  rw [so, fixed_map] at a
  obtain ⟨r, hr, q⟩ := (PMF.mem_support_map_iff _ _ _).1 a
  have q1 := congrArg Prod.fst q
  have q2 := congrArg (spent r.2.attemptsSpent ·.2) q
  refine ⟨r.2.attemptsSpent, o ++ r.1.2, vwalk_ask kit _ (y := .inl _) (st' := (standAt (w, s') r.2.attemptsSpent (o ++ r.1.2), lo))
    (lowH_bare_point kit _ _ _ lo _ _ ?_) (vwalk_ret kit _ _ _)⟩
  show _ ∈ (fixed g (_ <$> State.open realHooks e ts m (spent n S₀))).support
  rw [fixed_map]
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, Prod.ext q1 ?_⟩
  exact congrArg (fun x => (⟨[], _, x, o ++ r.1.2⟩ : Stand six)) q2
theorem bare_ora (x : Ora) (z : Stand six) : VWalk kit (machTab S g h) (z, lo) (bare (.move (.online (.ora x)))) (g x) (z, lo) :=
  vwalk_ask kit _ (y := .inl _) (st' := (z, lo)) (lowH_bare_point kit _ _ _ lo _ _ ((PMF.mem_support_pure_iff _ _).2 rfl)) (vwalk_ret kit _ _ _)
end MoulinMajority.Adaptive.OnBytes.Witness.Runs.Hand
