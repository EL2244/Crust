import RimeCapped.Levers.Proof.Any.Front.LinkRevealAim
import RimeCapped.Proof.Basics
import Common.Tools.Encoding
/-! # Any T of N: Reveal on one attempt, in the middle game and in the core -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open Levers.Mid (idx)
open RimeCapped.Mid (mean_each_succ)
variable {G : Sharing} {D : Draws G} {key : Key G} {ν : Names G} {t : St G} (a : Rho × Mat) (u : Rec G) (n : Fin G.ρ.T) {mu : Bytes}
  (live : Fin G.ρ.K → Option G.ρ.Fine) (others : Option (Fin G.ρ.T → Seed × HighPads G.ρ)) (j : Fin G.ρ.K)

theorem need_seq {α β : Type} (v : α) (k : α → Step D β) : (need (some v) >>= k).run = (k v).run := rfl
theorem lift_seq {α β : Type} (d : Code D α) (k : α → Step D β) : (liftM d >>= k).run = d >>= fun v => (k v).run :=
  bind_assoc d (fun v => pure (some v)) _
theorem leaves_all {α : Type} {P : α → Prop} (h : ∀ v, P v) (d : Code D α) : Leaves P d := by
  induction d with
  | ret v => exact h v
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem aim_leaves : Leaves (fun v => v.isSome → others.isSome ∧ (u.kept j).isSome) (aim (D := D) a t u n mu live others j).run := by
  rw [aim]
  cases others <;> cases live j <;> cases u.kept j <;> first | exact leaves_all (fun _ _ => ⟨rfl, rfl⟩) _ | exact fun h => nomatch h
theorem via_listed (mu : Bytes) (I : G.ρ.Places) (w : Vec 6 ℤ) :
    (each G.ρ.G fun m => challengeOf call mu (candidate I w m) : P _).via (Code.hash D) = listed D mu I w := by
  have e {α : Type} {n : ℕ} (d : Fin n → P α) : (each n d).via (Code.hash D) = each n fun j => (d j).via (Code.hash D) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [each_succ, via_bind, ih, via_pure]
  simp only [listed, e, via_challengeOf', via_call]
theorem each_map {α β : Type} {n : ℕ} (f : α → β) (d : Fin n → P α) : (each n fun j => f <$> d j) = (fun v j => f (v j)) <$> each n d := by
  induction n with
  | zero => exact congrArg pure (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [each_succ, ih, bind_map_left, map_bind, map_pure]
    exact bind_congr fun _ => bind_congr fun _ => congrArg pure (funext fun j => Fin.cases rfl (fun _ => rfl) j)
/-- A draw, then code that does not read it. -/
def withDraw {α β : Type} (p : PMF α) (d : Code D β) : Code D (α × β) := sample p >>= fun v => (v, ·) <$> d
theorem mean_withDraw {α β : Type} (p : PMF α) (d : Code D β) (T : Table D) (F : (α × β) × Table D → ℝ≥0∞) :
    mean (run (withDraw p d) T) F = mean p fun v => mean (run d T) fun r => F ((v, r.1), r.2) := by
  simp only [withDraw, mean_run_bind, mean_run_sample, mean_run_map]
/-- The draws of a loop may come last. -/
theorem mean_each_withDraw {α β : Type} {n : ℕ} (p : PMF α) (d : Fin n → Code D β) (T : Table D) (F : (Fin n → α × β) × Table D → ℝ≥0∞) :
    mean (run (each n fun j => withDraw p (d j)) T) F =
      mean (run (each n d) T) fun r => mean (each n fun _ => p) fun w => F (fun j => (w j, r.1 j), r.2) := by
  induction n generalizing T with
  | zero => simp only [each_zero, mean_run_pure, mean_pure']; exact congrArg (fun v => F (v, T)) (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [mean_each_succ]
    simp only [each_succ, mean_run_bind, mean_withDraw, ih, mean_run_pure]
    rw [mean_comm]
    refine congrArg _ (funext fun r => (mean_comm _ _ _).trans (congrArg _ (funext fun r' => congrArg _ (funext fun v => congrArg _ (funext fun w => ?_)))))
    exact congrArg (fun x => F (x, r'.2)) (funext fun j => Fin.cases rfl (fun _ => rfl) j)
theorem leaves_each {α : Type} {n : ℕ} {d : Fin n → Code D α} {P : Fin n → α → Prop} (h : ∀ j, Leaves (P j) (d j)) (T : Table D) :
    ∀ r ∈ (run (each n d) T).support, ∀ j, P j (r.1 j) := by
  induction n generalizing T with
  | zero => exact fun _ _ j => j.elim0
  | succ n ih =>
    intro r hr
    obtain ⟨v, hv, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨w, hw, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    exact Fin.cases (lawWith_leaves (h 0) T v hv) (ih (fun j => h j.succ) _ w hw)
/-- The core's state after Reveal on the attempt j, for the rank v.1 and the candidates v.2. -/
def aimedAt (t : St G) (ν : Names G) (u : Rec G) (mu : Bytes) (j : Fin G.ρ.K) (v : Fin G.ρ.k × Option (Fin G.ρ.k → Option (Bytes × Bytes × Challenge)))
    (s : Core.State G) : Core.State G :=
  { s with log := ⟨update s.log.attempts (ν.of u j) (some (attempt t ν u j (if (u.kept j).isSome then .shown else .done))),
    update s.log.teams (ν.team u.vw j) (aimTeam u j (v.2.bind (· v.1)) (s.log.teams (ν.team u.vw j))), v.2.elim s.log.aimed fun _ => mu :: s.log.aimed,
    s.log.flagged⟩ }
theorem reveal_one (hmu : mu.length = 64) {s : Core.State G} {g : Core.Stage} (hs : s.log.attempts (ν.of u j) = some (attempt t ν u j g))
    (hg : if (u.kept j).isSome then g = .kept else g = .drawn ∨ g = .dropped)
    (team : others.isSome → (live j).isSome → ∀ k, u.kept j = some k → ∃ J e m, t.joined u.vw = some J ∧ u.es j = some e ∧
      s.log.teams (ν.team u.vw j) = some m ∧ m.aim = none ∧ (m.offsets = J.os ∧ m.x = J.x j) ∧
        s.log.Others m.S m.num u.i fun v => v.stage = .shown ∧ ∃ k' ∈ v.kept, k'.e = some e ∧ k'.I = k.I)
    (f : Front.State D) (T : Table D) Φ :
    after a.2 key (Front.core D (.reveal (ν.of u j) (do
      let o ← others; let S' ← live j
      pure ⟨mu, u.sums j - u.sent j - ∑ m ∈ univ.erase n, pad (u.lows m j) ((o m).2 j).1,
        S' - (← (u.kept j).map fun k => u.fine j + steps k.I (k.y.2 - (u.y j).2)) - ∑ m, ((o m).2 j).2, G.ρ.rate u.pk⟩))) (world T f s) Φ =
    mean (run (withDraw (residue G.ρ.k) (aim (D := D) a t u n mu live others j).run) T) fun r =>
      Φ (some (idx a.2 (u.y j), (u.kept j).map fun k => steps k.I (k.y.2 - (u.y j).2), r.1.1)) (world r.2 f (aimedAt t ν u mu j r.1 s)) := by
  rw [after_core, mean_withDraw]
  have idle (z : Fin G.ρ.k) : aimedAt t ν u mu j (z, none) s =
      { s with log := s.log.put (ν.of u j) (attempt t ν u j (if (u.kept j).isSome then .shown else .done)) } := by
    simp only [aimedAt, aimTeam, Option.bind_none, Option.getD_none, update_eq_self]; rfl
  have q' : (attempt t ν u j g).val = u.y j := rfl
  have q'' : (attempt t ν u j g).stage = g := rfl
  have live' : g ∈ [Core.Stage.drawn, .dropped, .kept] := by split_ifs at hg; · simp [hg]
                                                             · rcases hg with rfl | rfl <;> simp
  simp only [world, Core.answer, hs, Option.filter_some, q'', live', decide_true, if_true, Option.elim_some, q']
  refine (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun z => ?_))
  rcases hk : u.kept j with _ | k
  · have : (aim (D := D) a t u n mu live others j).run = pure none := by
      rw [aim, hk]; cases others <;> cases live j <;> rfl
    rw [this, mean_run_pure, idle]
    simp [attempt, hk, mean_lawWith_pure, idx]
  rw [hk] at hg
  obtain rfl : g = .kept := hg
  have quiet (h : others = none ∨ live j = none) : (aim (D := D) a t u n mu live others j).run = pure none := by
    rw [aim]; rcases others with _ | o
    · rfl
    · rw [h.resolve_left nofun]; rfl
  rcases ho : others with _ | o
  · rw [← ho, quiet (.inl ho), mean_run_pure, idle]
    simp [attempt, hk, mean_lawWith_pure, idx, ho, Core.Record.aims]
  rcases hl : live j with _ | S'
  · rw [← ho, quiet (.inr hl), mean_run_pure, idle]
    simp [attempt, hk, mean_lawWith_pure, idx, ho, Core.Record.aims]
  obtain ⟨J, e, m, hJ, he, m1, m2, ⟨m4, m5⟩, m3⟩ := team (by simp [ho]) (by simp [hl]) k hk
  let w := position (J.os e (beta (J.x j))) k.I (u.sums j - (u.sent j - idx a.2 (u.y j)) - ∑ m ∈ univ.erase n, pad (u.lows m j) ((o m).2 j).1)
    (S' - u.fine j - ∑ m, ((o m).2 j).2)
  have e1 : (aim (D := D) a t u n mu live (some o) j).run = (each G.ρ.G fun m => challengeOf call mu (candidate k.I w m) : P _).via (Code.hash D) >>=
      fun hs => pure (some (chosen u.pk mu k.I w hs)) := by
    rw [aim, hl, hk, hJ, he, need_seq, need_seq, need_seq, need_seq, need_seq, via_listed]
    exact lift_seq _ _
  let x : Levers.Core.Aim G.ρ := ⟨mu, u.sums j - u.sent j - ∑ m ∈ univ.erase n, pad (u.lows m j) ((o m).2 j).1,
    S' - (u.fine j + steps k.I (k.y.2 - (u.y j).2)) - ∑ m, ((o m).2 j).2, G.ρ.rate u.pk⟩
  have e2 : position (m.offsets e (beta m.x)) k.I (index (image a.2 (u.y j)) + x.up) (steps k.I (k.y.2 - (u.y j).2) + x.fine) = w := by
    rw [m4, m5]
    congr 1
    · unfold idx; simp only [x]; abel
    · simp only [x]; abel
  have e3 : s.log.aims (ν.of u j) (attempt t ν u j .kept) (some x) = some (ν.team u.vw j, m, x, e) := by
    simp only [Core.Record.aims, attempt, hJ, hk, he, Option.map_some, Option.bind_eq_bind, Option.bind_some, m1]
    exact if_pos ⟨hmu, m2, m3⟩
  have q : (attempt t ν u j .kept).kept = some ⟨some e, k.I, k.y.2 - (u.y j).2⟩ := by simp [attempt, hk, hJ, he]
  rw [e1, mean_run_bind]
  simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, q, Option.elim_some]
  rw [e3]
  simp only [Option.elim_some, e2, challenges, each_map, mean_run_pure, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_pure]
  refine Eq.trans (congrArg _ (funext fun v => ?_)) (mean_run_via (each G.ρ.G fun m => challengeOf call mu (candidate k.I w m)) T fun hs tb h =>
    Φ (some (idx a.2 (u.y j), some (steps k.I (k.y.2 - (u.y j).2)), z))
      ({ f with table := tb }, aimedAt t ν u mu j (z, some (chosen u.pk mu k.I w hs)) s, h)).symm
  simp only [aimedAt, aimTeam, chosen, picked, Option.bind_some, Option.elim_some, hk, m1, x]
  rcases pick (fun m => (v.1 m).2) (G.ρ.rate u.pk k.I w fun m => (v.1 m).2) z with _ | p
  · simp [attempt, hk, hJ, he, Core.Record.put, idx, ← m1]
  · simp [attempt, hk, hJ, he, Core.Record.put, idx]
end RimeCapped.Levers.Any.Middle
