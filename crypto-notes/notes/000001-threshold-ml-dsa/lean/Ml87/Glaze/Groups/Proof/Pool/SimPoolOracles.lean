import Ml87.Glaze.Groups.Proof.Pool.SimFrameLow
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.SimPoolOracles` for keys on small groups.
/-! # The last hop: oracle calls, corruptions and commands -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {Qa Qs : ℕ} {k : Public} {s : Left Γ ν} {t : Right Γ ν}

theorem left_oracle (y) (s : Left Γ ν) : left ν C Qa Qs k (.oracle y) s =
    (lawWith (topHost ν C Qa) (oracles y) s.2).map fun r => (r.1, s.1, r.2) := by
  simp only [left, under, calling, lawWith_map, PMF.map_comp]; rfl
theorem right_oracle (y) (t : Right Γ ν) : right ν C Qa Qs k (.oracle y) t =
    (lawWith (checkHost Qa Qs) (below ν C none (.inl y) t.stand) t.2).map fun r => (r.1.1, (t.log, t.st, r.1.2), r.2) := by
  simp only [right, under, standing, lawWith_map, PMF.map_comp]; rfl
theorem follows_oracle (row : Γ.OnLines) (y) : Follows ν C Qa Qs k (.oracle y) := fun s t h => by
  rw [left_oracle, right_oracle]
  rcases y with x | z | z
  · have e : lawWith (checkHost Qa Qs) (below ν C none (.inl (.inl x)) t.stand) t.2 = (peek (s.hash x) (Common.unif Out)).map fun v =>
        ((v, t.stand), t.cfg, update t.table (.inl x) (some v)) := by
      simp only [below, move, lawWith_map, lawWith_call, check_oracle, env_eq, PMF.map_comp, ← h.tables.hash x]; rfl
    rw [e, show lawWith (topHost ν C Qa) (oracles (.inl x)) s.2 = _ from (lawWith_call ..).trans (top_hash ..), PMF.map_comp, PMF.map_comp]
    exact coupled_maps _ fun v hv => .inr ⟨rfl, h.hash (peek_eq hv)⟩
  · have e : lawWith (checkHost Qa Qs) (below ν C none (.inl (.inr (.inl z))) t.stand) t.2 = (peek (s.key.ora z) z.law).map fun v =>
        ((v, t.stand), t.cfg, update t.table (.inr z) (some v)) := by
      simp only [below, move, lawWith_map, lawWith_call, check_oracle, env_eq, PMF.map_comp, ← h.tables.ora z]; rfl
    rw [e, show lawWith (topHost ν C Qa) (oracles (.inr (.inl z))) s.2 = _ from (lawWith_call ..).trans (top_ora ..), PMF.map_comp,
      PMF.map_comp]
    exact coupled_maps _ fun v _ => .inr ⟨rfl, h.ora z v⟩
  · have e : lawWith (topHost ν C Qa) (oracles (.inr (.inr z))) s.2 =
        (lawWith (lowL C) (oracle z) s.2.2.2).map fun r => (r.1, s.hash, s.up, r.2) := by
      refine (lawWith_call ..).trans ((top_mid ..).trans ?_)
      simp only [upper, lawWith_map, PMF.map_comp]; rfl
    have e' : (lawWith (checkHost Qa Qs) (below ν C none (.inl (.inr (.inr z))) t.stand) t.2).map
        (fun r => (r.1.1, (t.log, t.st, r.1.2), r.2)) = (lawWith (lowR ν C Qa Qs none) (ora₂ z) (t.stand, t.2)).map
        fun r => ((r.1, (t.log, t.st, r.2.1), r.2.2) : _ × Right Γ ν) := by rw [lowR_ora₂, PMF.map_comp]; rfl
    rw [e, PMF.map_comp]
    exact e' ▸ Coupled.map (coupled_mono (sim_oracle row z s.2.2.2 (t.stand, t.2) h) fun r r' e => e.imp_left .inr)
theorem follows_corrupt (i) : Follows ν C Qa Qs k (.corrupt i) := fun s t h => by
  simp only [left, right, under, calling, standing, lawWith_pure, PMF.pure_map]
  exact Coupled.pure (.inr ⟨rfl, h⟩)
/-- A command enters both logs. -/
theorem Rel.started (h : Rel C k s t) (i run x y y₁) :
    Rel C k ((s.log.add (.step i run (.inl x) y []), s.1.2), s.2) ((t.log.add (.step i run (.inl x) y []), t.1.2),
      { t.cfg with log := t.cfg.log.add (.step i run (.inl x) y₁ []) }, t.table) where
  log := congrArg (Log.add · _) h.log
  logs := { h.logs with
    corrupt l := by simpa [Log.Corrupt, Log.add, Left.log, Right.cfg] using h.logs.corrupt l
    started l r c := by
      have := h.logs.started l r c
      simp only [Log.Started, Log.add, Left.log, Right.cfg, List.mem_cons, Event.step.injEq, exists_or] at this ⊢
      refine or_congr ?_ this
      simp
    noted l r c := by
      constructor <;> rintro ⟨x', o, n, e, hn⟩ <;> rcases List.mem_cons.1 e with e | e
      · cases e; cases hn
      · exact (h.logs.noted l r c).1 ⟨x', o, n, e, hn⟩
      · cases e; cases hn
      · exact (h.logs.noted l r c).2 ⟨x', o, n, e, hn⟩ }
  tables := { h.tables with }
  seats := { h.seats with sat i id p hp := { h.seats.sat i id p hp with } }
  parties := { h.parties with }
  pools := ⟨h.pools.absent, fun id q hq => (h.pools.present id q hq).imp fun _ a => ⟨a.1, { a.2 with }⟩⟩
  good := h.good
/-- What a command does to a ledger. -/
def commanded (k : Public) (run : ℕ) (x : Command (types Γ)) (l : Ledger Γ) : Said Γ × Ledger Γ :=
  match x with
  | .sign r => if r.share = holding k then (.done, { l with approved := update l.approved run (some r.msg) }) else (.refused, l)
  | _ => (.refused, l)
theorem control_command (i run x) (l : Ledger Γ) : control k i run (.inl x) l = pure (commanded k run x l) := by cases x <;> rfl
theorem follows_command (i run x) : Follows ν C Qa Qs k (.step i run (.inl x)) := fun s t h => by
  by_cases ok : Runs C Qa Qs s.log i run (.inl x)
  swap
  · rw [left_refused _ _ _ _ ok, right_refused _ _ _ _ (h.log ▸ ok)]; exact Coupled.pure (.inr ⟨rfl, h⟩)
  have st := h.parties.stand i ok.1
  rw [left_step _ _ _ _ ok, right_inner _ _ _ _ (h.log ▸ ok) (by simp) (f := fun r => .inner r.1) rfl]
  simp only [stepping, lawWith_map, lawWith_within, control_command, lawWith_pure, PMF.pure_map, ahead, move, lawWith_call]
  rw [check_step Qa Qs (i := i) (run := run) (x := .inl x) ⟨fun e => ok.1 ((h.logs.corrupt i).1.1 e), trivial, fun e c a => ok.2.2 e c ((h.logs.started ..).1 a)⟩]
  simp only [control_command, lawWith_pure, PMF.pure_map, PMF.pure_bind, (h.parties.key i ok.1).1]
  have led : (t.st i).1.2.1 = s.ledger i := by rw [st]
  refine Coupled.pure (.inr ⟨by rw [led], ?_⟩)
  have pools (l : Ledger Γ) : (commanded k run x l).2.pools = l.pools := by
    cases x <;> simp only [commanded] <;> split_ifs <;> rfl
  have := (h.own ok.1 (l := (commanded k run x (s.ledger i)).2) (l₁ := (commanded k run x (t.cfg.state i).2.1).2) (h.parties.key i ok.1).2
    ?_ (by simpa only [pools] using h.parties.pools i ok.1) (by simp only [pools]; exact h.seats.ledger i ok.1)
    (by simpa only [pools] using h.seats.entered i)).started i run x
    (.inner (commanded k run x (s.ledger i)).1) (commanded k run x (t.cfg.state i).2.1).1
  · simp only [led, (h.parties.key i ok.1).1] at this ⊢
    exact this
  · have := h.parties.approved i ok.1
    cases x <;> simp only [commanded] <;> first | exact this | (split_ifs <;> simp only [this])
theorem onOracles : OnOracles := fun Γ ν C Qa Qs k x row _ hx => by
  rcases x with y | ⟨i, run, x | x⟩ | i | ⟨c, x⟩
  exacts [follows_oracle row y, follows_command i run x, (by cases hx), follows_corrupt i, by cases hx]

end Glaze.Game.Joined.Hybrid
