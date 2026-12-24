import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsMasks
import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsLoop
-- A copy of `Glaze.Centred.Game.Proof.Sessions.AnswerHosts` at the constants of ML-DSA-87.
/-! # Sessions: the operations of Answer under the two hosts -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal

variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)
  (K : Party Γ.ρ → Party Γ.ρ → B32)

theorem tabled_ro (z : Ora Γ) (T : Table Γ) : tabled g (.inr z) T = ro Ora.law z T := by
  rcases h : T z with _ | v
  · rw [ro_none _ h]; simp only [tabled, h, Option.elim]
  · rw [ro_some _ h]; simp only [tabled, h, Option.elim]; rfl
/-- A program on the typed oracles, in the simulator. -/
theorem served_ora {Q σ α : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog (Ora Γ) Ora.Ans α) (s : Sim Γ) (u : σ) :
    lawWith h (p.serve Sim.ora s) u = (lawWith (ro Ora.law) p s.table).map fun r => ((r.1, { s with table := r.2 }), u) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => simp only [via_pure, serve_pure, lawWith_pure, PMF.pure_map]
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, lawWith_sample_seq, ih, PMF.map_bind]
  | hc x k ih =>
    rw [serve_seq, serve_call, lawWith_seq, lawWith_call_seq, PMF.map_bind]
    rw [Sim.ora]
    rcases e : s.table x with _ | v
    · simp only [ro_none _ e, Option.elim, lawWith_map, lawWith_sample, PMF.bind_map]
      exact congrArg _ (funext fun v => ih v _)
    · simp only [ro_some _ e, Option.elim, lawWith_pure, PMF.pure_bind, ih]
/-- The same program, in the real run. -/
theorem linked_ora {α : Type} (i : Party Γ.ρ) (p : Prog (Ora Γ) Ora.Ans α) (z : Pools Γ) (T : Table Γ) :
    lawWith (tabled g) ((p.via ora).serve (link i) z) T = (lawWith (ro Ora.law) p T).map fun r => ((r.1, z), r.2) := by
  induction p using Prog.induction_do generalizing T with
  | hp a => simp only [via_pure, serve_pure, lawWith_pure, PMF.pure_map]
  | hs β l k ih => simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, lawWith_sample_seq, ih, PMF.map_bind]
  | hc x k ih =>
    rw [via_bind, via_call, serve_seq, ora, serve_call, lawWith_seq, lawWith_call_seq, PMF.map_bind]
    simp only [link, lawWith_map, lawWith_call, PMF.bind_map, tabled_ro]
    exact congrArg _ (funext fun r => ih r.1 r.2)
/-- The statement was proved in the pool. -/
def Shown (z : Pools Γ) (id : B32) (x : Claimed Γ) : Prop := ∃ p ∈ z id, p.proved x ≠ none
theorem left_check (i id x) (L : LeftSt Γ) :
    leftOp U j g d a i (.check id x) L = .pure (decide (Shown L.1.1.1.pools id x), L) := by
  have e : check (some i) (.check id x) L.1.1.1.pools = pure (decide (Shown L.1.1.1.pools id x), L.1.1.1.pools) := by
    rcases h : L.1.1.1.pools id with _ | p
    · simp [check, poolFor, Ask.pool, Shown, Ask.refuse, h]
    · simp only [check, poolFor, Ask.pool, h, Option.elim, Pool.serve, map_pure]; rw [← h, update_eq_self]; simp [h, Shown]
  simp only [leftOp, leftHost, under, reading, watched, real, operate, ask, serve_map, serve_call, link, e, map_pure, pure_bind,
    lawWith_pure, PMF.pure_map, update_eq_self]; rfl
theorem now_check (i id x) (R : NowSt U Z) :
    nowOp U Z j g N d a K i (.check id x) R = .pure (decide (Shown R.1.1.pools id x), R) := by
  have e : midCheck U Z j R.1.1 (some i) (.check id x) = pure (decide (Shown R.1.1.pools id x), R.1.1) := by
    rcases h : R.1.1.pools id with _ | p
    · simp [midCheck, poolFor, Ask.pool, Shown, Ask.refuse, h]
    · simp only [midCheck, poolFor, Ask.pool, h, Option.elim, Pool.serve, map_pure]; rw [← h, update_eq_self]; simp [h, Shown]
  simp only [nowOp, nowHost, under, mid, midBare, midOp, e, map_pure, lawWith_pure, PMF.pure_map]; rfl
theorem left_respond (i id S n ct c os) (L : LeftSt Γ) : leftOp U j g d a i (.respond id S n ct c os) L =
    (maskRun (L.1.1.1.vault i).pair ct n i S L.2).map fun r => (modq (((L.1.1.1.vault i).drawn (id, n)).elim 0 (·.2.1)) +
      timesShare (Γ := Γ) c ((L.1.1.1.vault i).key.share S i) + r.1, L.1, r.2) := by
  have e : masks (fun l => ora (.mask ((L.1.1.1.vault i).pair l) ct n)) S i =
      (masks (M := Prog (Ora Γ) Ora.Ans) (fun l => call (Ora.mask ((L.1.1.1.vault i).pair l) ct n)) S i).via ora := by
    simp only [masks, forMembers, via_bind, via_each, via_ite, via_call, via_pure]
  simp only [leftOp, leftHost, under, reading, watched, real, operate, e, bind_pure_comp, serve_map, lawWith_map, linked_ora,
    PMF.map_comp, maskRun]
  congr 1; funext r; simp only [comp_apply, update_eq_self]; rfl
variable {U Z} in
/-- The answer of the core to a release at the place `m`, and its next state. -/
def release (c : Core U Z) (m : ℕ) (π : Party Γ.ρ → Score × ℤ) : Option Pair × Core U Z :=
  (c.1.1 m).elim (none, c) fun z => if z.toSeen.Allows (.release π) ∧ c.1.2 < N.s then
    (some (∑ l ∈ z.team.set \ U.1, (z.drawn l).elim 0 (·.2.2) + shifted ((z.closed.bind (·.1)).getD 0) d.secret),
      (update c.1.1 m (some { z with released := True }), c.1.2 + 1), c.2) else (none, c)
theorem low_release (id n m π) (u : (Core U Z × Track Γ) × Stock Γ) : under now (celled U Z g N d a) (.core id n m (.release π)) u =
    .pure ((release N d u.1.1 m π).1, ((release N d u.1.1 m π).2, u.1.2), u.2) := by
  rcases e : u.1.1.1.1 m with _ | z
  · simp only [under, celled, coreBy, route_none e (x := .release π) nofun, map_pure, serve_pure, lawWith_pure, PMF.pure_map, release, e]
    rfl
  · simp only [under, celled, coreBy, route_some e, release, e, Option.elim, Test.Act.isRelease, forall_const]
    split_ifs <;> simp only [actBy, map_pure, serve_pure, lawWith_pure, PMF.pure_map] <;> rfl
/-- What the simulator hands to the core at a release. -/
def proofOf (s : Sim Γ) (id : B32) (n : ℕ) (ct : Dig) (c : Chal) (os : Party Γ.ρ → Score) (l : Party Γ.ρ) : Score × ℤ :=
  ((s.pools id).map fun p => (os l - (p.shares n).elim 0 (· l), (p.proved (n, l, ct, c, os l)).getD 0)).getD 0
variable {U Z} in
/-- The simulator's state after a response. -/
abbrev responded (R : NowSt U Z) (T : Table Γ) (ct : Dig) (n : ℕ) (i : Party Γ.ρ) (z : Response) (c : Core U Z) : NowSt U Z :=
  (({ R.1.1 with table := T, bare := update R.1.1.bare (ct, n) (update (R.1.1.bare (ct, n)) i (some z)) }, R.1.2), (c, R.2.1.2), R.2.2)
variable {U Z} in
/-- The last response, short of the masks shared with `U`. -/
def lastBare (R : NowSt U Z) (i : Party Γ.ρ) (S : Finset (Party Γ.ρ)) (n : ℕ) (ct : Dig) (c : Chal) (y : Option Pair) : Response :=
  modq (y.getD 0).1 + ∑ l ∈ S \ U.1, timesShare (Γ := Γ) c (((Γ.test U Z).seen d).share S l) -
    scale c (modq ((Γ.test U Z).seen d).secret.1) - ∑ l ∈ (S \ U.1).erase i, (R.1.1.bare (ct, n) l).getD 0
theorem now_respond (i id S n ct c os) (R : NowSt U Z) : nowOp U Z j g N d a K i (.respond id S n ct c os) R =
    (maskRun (fun l => K (min i l) (max i l)) ct n i (S ∩ U.1) R.1.1.table).bind fun r =>
      if ∀ l ∈ (S \ U.1).erase i, R.1.1.bare (ct, n) l ≠ none then
        let y := release N d R.2.1.1 (R.1.1.place id n) (proofOf R.1.1 id n ct c os)
        .pure (lastBare d R i S n ct c y.1 + r.1, responded R r.2 ct n i (lastBare d R i S n ct c y.1) y.2)
      else (Common.unif Response).map fun z => (z + r.1, responded R r.2 ct n i z R.2.1.1) := by
  simp only [nowOp, nowHost, under, mid, midBare, midOp, lawWith_map, lawWith_seq, served_ora, PMF.bind_map, PMF.map_bind, maskRun]
  congr 1; funext r
  simp only [comp_apply]
  split_ifs
  · simp only [low, lawWith_seq, lawWith_call, low_release, PMF.pure_bind, lawWith_pure, PMF.pure_map]; rfl
  · simp only [lawWith_sample_seq, lawWith_pure, PMF.map_bind, PMF.pure_map]; rfl
/-- The checks of Answer, under a host whose checks change nothing. -/
theorem answer_run {σ : Type} {h : (x : Op Γ) → σ → PMF (x.Ans × σ)} {u : σ} {z : Pools Γ}
    (e : ∀ id x, h (.check id x) u = .pure (decide (Shown z id x), u)) (k i run id b) {l : Ledger Γ} {p ct n c os}
    (hp : l.pools id = some p) (st : p.stage b = .proved ct n c os) : lawWith h (control k i run (.inr (.answer id b)) l) u =
      if ∀ l ∈ p.set.erase i, Shown z id (p.order.number b n, l, ct, c, os l) then
        (h (.respond id p.set (p.order.number b n) ct c os) u).map fun r => ((.response r.1, l.staged id p b .used), r.2)
      else .pure ((.refused, l.staged id p b .used), u) := by
  have e1 : lawWith h (forMembers (p.set.erase i) true fun j => op (.check id (p.order.number b n, j, ct, c, os j))) u =
      .pure (fun l => decide (l ∈ p.set.erase i → Shown z id (p.order.number b n, l, ct, c, os l)), u) := lawWith_each_pure fun l => by
    split_ifs with c
    · refine ((lawWith_call ..).trans (e ..)).trans ?_; simp [c]
    · rw [lawWith_pure]; simp only [c, false_imp_iff, decide_true]
  simp only [control, hp, st, lawWith_seq, e1, PMF.pure_bind, decide_eq_true_eq]
  split_ifs
  · simp only [bind_pure_comp, lawWith_map, op, lawWith_call]
  · rfl
/-- A block that is not proved gets a refusal. -/
theorem answer_refused (k i run id b) {l : Ledger Γ} (h : ∀ p ∈ l.pools id, ∀ ct n c os, p.stage b ≠ .proved ct n c os) :
    control k i run (.inr (.answer id b)) l = pure (.refused, l) := by
  simp only [control]
  split
  · split
    · exact absurd ‹_› (h _ ‹_› _ _ _ _)
    · rfl
  · rfl

end Glaze.Game.Sess
