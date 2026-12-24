import RimeCapped.Proof.Any.Front.LinkRevealAim
import RimeCapped.Proof.Basics
import Common.Tools.Encoding
/-! # Any T of N: Reveal on one attempt, in the middle game and in the core -/
noncomputable section
namespace RimeCapped.Any.Middle
open Classical Finset Function Common Row
open scoped ENNReal
open RimeCapped.Mid (idx)
variable {G : Sharing} {D : Draws G} {key : Key G} {ν : Names G} {t : St G} (a : Rho × Mat) (u : Rec G) (n : Fin G.ρ.T) {mu : Bytes}
  (live : Fin G.ρ.K → Option G.ρ.Fine) (others : Option (Fin G.ρ.T → Seed × HighPads G.ρ)) (j : Fin G.ρ.K)

theorem need_seq {α β : Type} (v : α) (k : α → Step D β) : (need (some v) >>= k).run = (k v).run := rfl
theorem lift_seq {α β : Type} (d : Code D α) (k : α → Step D β) : (liftM d >>= k).run = d >>= fun v => (k v).run :=
  bind_assoc d (fun v => pure (some v)) _
theorem aim_leaves : Leaves (fun v => v.isSome → others.isSome ∧ (u.kept j).isSome) (aim (D := D) a u n mu live others j).run := by
  rw [aim]
  cases others <;> cases live j <;> cases u.kept j <;> first | exact fun _ _ _ => ⟨rfl, rfl⟩ | exact fun h => nomatch h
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
/-- The core's state after Reveal on the attempt j. -/
def aimedAt (t : St G) (ν : Names G) (u : Rec G) (mu : Bytes) (j : Fin G.ρ.K) (x : Option (Bytes × Bytes × Challenge)) (s : Core.State G) :
    Core.State G :=
  { s with log := ⟨update s.log.attempts (ν.of u j) (some (attempt t ν u j (if (u.kept j).isSome then .shown else .done))),
    update s.log.teams (ν.team u.vw j) (aimTeam u j x (s.log.teams (ν.team u.vw j))), x.elim s.log.aimed fun _ => mu :: s.log.aimed, s.log.flagged⟩ }
theorem reveal_one (hmu : mu.length = 64) {s : Core.State G} {g : Core.Stage} (hs : s.log.attempts (ν.of u j) = some (attempt t ν u j g))
    (hg : if (u.kept j).isSome then g = .kept else g = .drawn ∨ g = .dropped)
    (team : others.isSome → (live j).isSome → ∀ k, u.kept j = some k → (t.joined u.vw).isSome ∧ ∃ m, s.log.teams (ν.team u.vw j) = some m ∧
      m.aim = none ∧ s.log.Others m.S m.num u.i fun v => v.stage = .shown ∧ ∃ k' ∈ v.kept, k'.e = some k.e ∧ k'.I = k.I)
    (f : Front.State D) (T : Table D) Φ :
    after a.2 key (Front.core D (.reveal (ν.of u j) (do
      let o ← others; let S' ← live j
      pure ⟨mu, u.sums j - u.sent j - ∑ m ∈ univ.erase n, pad (u.lows m j) ((o m).2 j).1,
        S' - (← (u.kept j).map fun k => u.fine j + steps k.I (k.y.2 - (u.y j).2)) - ∑ m, ((o m).2 j).2⟩))) (world T f s) Φ =
    mean (run (aim (D := D) a u n mu live others j).run T) fun r => Φ (some (idx a.2 (u.y j), (u.kept j).map fun k => steps k.I (k.y.2 - (u.y j).2)))
      (world r.2 f (aimedAt t ν u mu j r.1 s)) := by
  rw [after_core]
  have idle : aimedAt t ν u mu j none s = { s with log := s.log.put (ν.of u j) (attempt t ν u j (if (u.kept j).isSome then .shown else .done)) } := by
    simp only [aimedAt, aimTeam, Option.bind_none, Option.getD_none, update_eq_self]; rfl
  rcases hk : u.kept j with _ | k
  · have : (aim (D := D) a u n mu live others j).run = pure none := by
      rw [aim, hk]; cases others <;> cases live j <;> rfl
    rw [this, mean_run_pure, idle]
    rw [hk] at hg
    rcases hg with rfl | rfl <;> simp [world, Core.answer, hs, attempt, hk, Option.filter, mean_lawWith_pure, idx]
  rw [hk] at hg
  obtain rfl : g = .kept := hg
  have quiet (h : others = none ∨ live j = none) : (aim (D := D) a u n mu live others j).run = pure none := by
    rw [aim]; rcases others with _ | o
    · rfl
    · rw [h.resolve_left nofun]; rfl
  rcases ho : others with _ | o
  · rw [← ho, quiet (.inl ho), mean_run_pure, idle]
    simp [world, Core.answer, hs, attempt, hk, Option.filter, mean_lawWith_pure, idx, ho, Core.Record.aims]
  rcases hl : live j with _ | S'
  · rw [← ho, quiet (.inr hl), mean_run_pure, idle]
    simp [world, Core.answer, hs, attempt, hk, Option.filter, mean_lawWith_pure, idx, ho, Core.Record.aims]
  obtain ⟨jo, m, m1, m2, m3⟩ := team (by simp [ho]) (by simp [hl]) k hk
  obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.1 jo
  let w := highs a.2 k.e k.I (u.sums j - (u.sent j - idx a.2 (u.y j)) - ∑ m ∈ univ.erase n, pad (u.lows m j) ((o m).2 j).1)
    (S' - u.fine j - ∑ m, ((o m).2 j).2)
  have e1 : (aim (D := D) a u n mu live (some o) j).run = (challengeOf call mu w).via (Code.hash D) >>= fun v =>
      pure (some (mu ++ w1Encode w, v.1, v.2)) := by
    rw [aim, hl, hk, need_seq, need_seq, need_seq, via_challengeOf']
    simp only [via_call]
    exact lift_seq _ _
  let x : RimeCapped.Core.Aim G.ρ := ⟨mu, u.sums j - u.sent j - ∑ m ∈ univ.erase n, pad (u.lows m j) ((o m).2 j).1,
    S' - (u.fine j + steps k.I (k.y.2 - (u.y j).2)) - ∑ m, ((o m).2 j).2⟩
  have e2 : highs a.2 k.e k.I (index (image a.2 (u.y j)) + x.up) (steps k.I (k.y.2 - (u.y j).2) + x.fine) = w := by
    congr 1
    · unfold idx; simp only [x]; abel
    · simp only [x]; abel
  have e3 : s.log.aims (ν.of u j) (attempt t ν u j .kept) (some x) = some (ν.team u.vw j, m, x, k.e) := by
    simp only [Core.Record.aims, attempt, hJ, hk, Option.map_some, Option.bind_eq_bind, Option.bind_some, m1]
    exact if_pos ⟨hmu, m2, m3⟩
  have e4 : Core.answer D.laws a.2 key (.reveal (ν.of u j) (some x)) s = challengeOf call mu w >>= fun v =>
      pure (some (idx a.2 (u.y j), some (steps k.I (k.y.2 - (u.y j).2))), aimedAt t ν u mu j (some (mu ++ w1Encode w, v.1, v.2)) s) := by
    have q : (attempt t ν u j .kept).kept = some ⟨some k.e, k.I, k.y.2 - (u.y j).2⟩ := by simp [attempt, hk, hJ]
    have q' : (attempt t ν u j .kept).val = u.y j := rfl
    have q'' : (attempt t ν u j .kept).stage = .kept := rfl
    simp only [Core.answer, hs, Option.filter_some, q'', List.mem_cons, reduceCtorEq, or_true, true_or, decide_true, if_true, Option.elim_some, q, e3,
      q', e2, bind_assoc, pure_bind]
    refine bind_congr fun v => ?_
    simp [aimedAt, aimTeam, hk, m1, attempt, hJ, Core.Record.put, idx, x]
  rw [e1, mean_run_bind]
  show mean (lawWith _ (Core.answer D.laws a.2 key (.reveal (ν.of u j) (some x)) s) T.hashes) _ = _
  rw [e4]
  simp only [mean_run_pure, mean_lawWith_seq, mean_lawWith_pure]
  exact (mean_run_via (challengeOf call mu w) T fun v tb h => Φ (some (idx a.2 (u.y j), some (steps k.I (k.y.2 - (u.y j).2))))
    ({ f with table := tb }, aimedAt t ν u mu j (some (mu ++ w1Encode w, v.1, v.2)) s, h)).symm
end RimeCapped.Any.Middle
