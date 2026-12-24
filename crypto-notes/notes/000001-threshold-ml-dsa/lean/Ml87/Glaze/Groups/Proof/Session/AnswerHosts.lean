import Ml87.Glaze.Groups.Proof.Session.StepsMasks
import Ml87.Glaze.Groups.Proof.Session.StepsLoop
import Ml87.Glaze.Groups.Proof.Session.StepsTie
-- A copy of `Ml87.Glaze.Joined.Proof.Session.AnswerHosts` for keys on small groups.
/-! # Sessions: the operations of Answer under the two hosts -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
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
def Shown (z : Pools Γ) (id : Sid) (x : Claimed Γ) : Prop := ∃ p ∈ z id, p.proved x ≠ none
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
/-- The link of quartet `n`, once it is named. -/
def linkIn (z : Pools Γ) (id : Sid) (n : ℕ) : Option Four :=
  ((z id).bind fun p => do let τ ← p.tossed; let u ← p.links; if n < p.order.quartets then some (p.link τ n (u n), u n) else none).map (·.1)
theorem left_linkIn (i id n) (L : LeftSt Γ) : leftOp U j g d a i (.link id n) L = .pure (linkIn L.1.1.1.pools id n, L) := by
  rcases h : L.1.1.1.pools id with _ | p <;>
    simp only [leftOp, leftHost, under, reading, watched, real, operate, ask, serve_map, serve_call, link, check, poolFor, Ask.pool, h, Option.elim, Pool.serve,
      map_pure, pure_bind, lawWith_pure, PMF.pure_map, update_eq_self, linkIn]
  · rfl
  · rw [← h, update_eq_self, h]; rfl
theorem now_linkIn (i id n) (R : NowSt U Z) : nowOp U Z j g N d a K i (.link id n) R = .pure (linkIn R.1.1.pools id n, R) := by
  rw [now_op]
  rcases h : R.1.1.pools id with _ | p <;>
    simp only [midOp, lawWith_map, midCheck_eq, poolFor, Ask.pool, h, Option.elim, Pool.serve, map_pure, lawWith_pure, PMF.pure_map, linkIn]
  · rfl
  · rw [put_same h]; rfl
theorem left_label (i z) (L : LeftSt Γ) : leftOp U j g d a i (.ora z) L = leftHost U g d a j (.ora z) L := by
  simp only [leftOp, leftHost, under, reading, watched, real, operate, ora, serve_map, serve_call, link, Functor.map_map, update_eq_self]; rfl
theorem left_respond (i id S n ct lab x os ls) (L : LeftSt Γ) : leftOp U j g d a i (.respond id S n ct lab x os ls) L =
    (maskRun (L.1.1.1.vault i).pair lab i S L.2).map fun r => (modp (((L.1.1.1.vault i).drawn (id, n)).elim 0 (·.2.1)) +
      timesShare (Γ := Γ) x.2 ((L.1.1.1.vault i).key.share S i) + r.1, L.1, r.2) := by
  have e : masks (fun l => ora (.mask ((L.1.1.1.vault i).pair l) lab)) S i =
      (masks (M := Prog (Ora Γ) Ora.Ans) (fun l => call (Ora.mask ((L.1.1.1.vault i).pair l) lab)) S i).via ora := by
    simp only [masks, forMembers, via_map, via_each, via_ite, via_call, via_pure]
  simp only [leftOp, leftHost, under, reading, watched, real, operate, e, bind_pure_comp, serve_map, lawWith_map, linked_ora,
    PMF.map_comp, maskRun]
  congr 1; funext r; simp only [comp_apply, update_eq_self]; rfl
variable {U Z} in
/-- The answer of the core to a release of attempt `m` in block `b`, and its next state. -/
def release (c : Core U Z) (b m : ℕ) (π : Party Γ.ρ → Score × ℤ) : Option Pair × Core U Z :=
  (c.1.blocks b).elim (none, c) fun y => if m < y.1.team.order.K ∧ y.1.Allows m (y.2 m).toShot (.release π) ∧ c.1.releases < N.s then
    (some (∑ l ∈ y.1.team.set \ U.1, ((y.2 m).drawn l).elim 0 (·.2.2) + shifted (((y.2 m).closed.bind (·.1)).getD 0) d.secret),
      acted c.1 b m y.1 y.2 (.release π) (y.2 m), c.2) else (none, c)
theorem low_release (id n b m π) (u : LowSt U Z) : lowHost U Z g N d a (.core id n (.act b m (.release π))) u =
    .pure ((release N d u.1.1 b m π).1, ((release N d u.1.1 b m π).2, u.1.2), u.2) := by
  rcases e : u.1.1.1.blocks b with _ | y
  · simp only [under, celled, coreBy, route_none e, map_pure, serve_pure, lawWith_pure, PMF.pure_map, release, e]
    rfl
  · simp only [under, celled, coreBy, route_some (p := y.1) (z := y.2) e, release, e, Option.elim, Test.Act.isRelease, forall_const]
    split_ifs <;> simp only [actBy, map_pure, serve_pure, lawWith_pure, PMF.pure_map] <;> rfl
variable {U Z} in
/-- The simulator's state after a response. -/
abbrev responded (R : NowSt U Z) (T : Table Γ) (lab : Dig) (i : Party Γ.ρ) (z : Response) (c : Core U Z) : NowSt U Z :=
  (({ R.1.1 with table := T, bare := update R.1.1.bare lab (update (R.1.1.bare lab) i (some z)) }, R.1.2), (c, R.2.1.2), R.2.2)
variable {U Z} in
/-- The last response, short of the masks shared with `U`. -/
def lastBare (R : NowSt U Z) (i : Party Γ.ρ) (S : Finset (Party Γ.ρ)) (lab : Dig) (c : Chal) (y : Option Pair) : Response :=
  modp (y.getD 0).1 + ∑ l ∈ S \ U.1, timesShare (Γ := Γ) c (((Γ.test U Z).seen d).share S l) -
    scale c (modp ((Γ.test U Z).seen d).secret.1) - ∑ l ∈ (S \ U.1).erase i, (R.1.1.bare lab l).getD 0
theorem now_respond (i S n ct lab x os ls) {id q} {R : NowSt U Z} (hq : R.1.1.pools id = some q) :
    nowOp U Z j g N d a K i (.respond id S n ct lab x os ls) R =
    (maskRun (fun l => K (min i l) (max i l)) lab i (S ∩ U.1) R.1.1.table).bind fun r =>
      if ∀ l ∈ (S \ U.1).erase i, R.1.1.bare lab l ≠ none then
        let y := release N d R.2.1.1 (place id (n / q.order.K)) (n % q.order.K) (proofOf q n ct x os ls)
        .pure (lastBare d R i S lab x.2 y.1 + r.1, responded R r.2 lab i (lastBare d R i S lab x.2 y.1) y.2)
      else (Common.unif Response).map fun z => (z + r.1, responded R r.2 lab i z R.2.1.1) := by
  simp only [now_op, midOp, lawWith_seq, served_ora, PMF.bind_map, PMF.map_bind, maskRun]
  congr 1; funext r
  simp only [comp_apply, hq, Option.elim]
  split_ifs
  · simp only [low, lawWith_map, lawWith_call, low_release, PMF.pure_bind, lawWith_pure, PMF.pure_map]; rfl
  · simp only [lawWith_sample, lawWith_pure, PMF.bind_map, PMF.map_bind, comp_apply, PMF.pure_map]; rfl
/-- The checks of Answer, under a host whose reads of the check change nothing. -/
theorem answer_run {σ : Type} {h : (x : Op Γ) → σ → PMF (x.Ans × σ)} {u : σ} {z : Pools Γ} (e₀ : ∀ id n, h (.link id n) u = .pure (linkIn z id n, u))
    (e : ∀ id x, h (.check id x) u = .pure (decide (Shown z id x), u)) (k i run id b ls) {l : Ledger Γ} {p ct n x os ℓ}
    (hp : l.pools id = some p) (st : p.stage b = .proved ct n x os ℓ) : lawWith h (control k i run (.inr (.answer id b ls)) l) u =
      if ls i = ℓ ∧ linkIn z id (p.order.number b n / 4) = some (∑ l ∈ p.set, ls l) ∧
          ∀ l ∈ before p.set i, Shown z id ⟨p.order.number b n, l, ct, x, os l, ls l⟩ then
        (h (.ora (.label ct n (onSet p.set os) (onSet p.set ls))) u).bind fun w =>
          (h (.respond id p.set (p.order.number b n) ct w.1 x os ls) w.2).map fun r => ((.response r.1, l.staged id p b .used), r.2)
      else .pure ((.refused, l.staged id p b .used), u) := by
  have e1 : lawWith h (forMembers (before p.set i) true fun j => op (.check id ⟨p.order.number b n, j, ct, x, os j, ls j⟩)) u =
      .pure (fun l => decide (l ∈ before p.set i → Shown z id ⟨p.order.number b n, l, ct, x, os l, ls l⟩), u) := lawWith_each_pure fun l => by
    split_ifs with c
    · refine ((lawWith_call ..).trans (e ..)).trans ?_; simp [c]
    · rw [lawWith_pure]; simp only [c, false_imp_iff, decide_true]
  simp only [control, hp, st]
  rw [op, lawWith_call_seq, e₀, PMF.pure_bind, lawWith_seq, e1, PMF.pure_bind]
  simp only [decide_eq_true_eq]
  split_ifs
  · simp only [bind_pure_comp, lawWith_seq, lawWith_map, op, lawWith_call]
  · rfl
/-- A block that is not proved gets a refusal. -/
theorem answer_refused (k i run id b ls) {l : Ledger Γ} (h : ∀ p ∈ l.pools id, ∀ ct n x os ℓ, p.stage b ≠ .proved ct n x os ℓ) :
    control k i run (.inr (.answer id b ls)) l = pure (.refused, l) := by
  simp only [control]
  split
  · split
    · exact absurd ‹_› (h _ ‹_› _ _ _ _ _)
    · rfl
  · rfl

end Glaze.Game.Joined.Sess
