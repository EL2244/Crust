import Ml87.Glaze.Groups.Proof.Pool.SimJoinEnter
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.SimJoinValues` for keys on small groups.
/-! # The values of the calls in a step that joins a pool -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {Qa Qs : ℕ} {k : Public} {i : Party Γ.ρ} {id : Sid}

/-! ## The session -/
/-- The session lets `i` take its place. -/
abbrev Takes (c : Late Γ) (i : Party Γ.ρ) (S : Finset (Party Γ.ρ)) (B : Order Γ) : Prop := c.set = S ∧ c.order = B ∧ i ∈ S ∧ i ∈ c.admitted ∧ i ∉ c.taken
theorem take_yes {bad S B} {z : Sid → Option (Late Γ)} {c} (hc : z id = some c) (h : Takes c i S B) :
    (late Γ).own bad i (.take id S B) z = .pure (some 0, update z id (some (took c i))) := by
  simp only [hc, Option.elim_some, if_pos h]; rfl
theorem take_no {bad S B} {z : Sid → Option (Late Γ)} (h : ∀ c ∈ z id, ¬ Takes c i S B) : (late Γ).own bad i (.take id S B) z = .pure (none, z) := by
  rcases e : z id with _ | c <;> simp only [e]
  · rfl
  · rw [Option.elim_some, if_neg (h c e)]; rfl
theorem low_take (S B) (a : LowSt Γ) : lawWith (lowL C) (coin (.own i (.take id S B))) a =
    ((late Γ).own (· ∈ C) i (.take id S B) a.1.coins).map fun r => (r.1, { a.1 with coins := r.2 }, a.2) :=
  (lowL_own C i _ a).trans (PMF.map_comp ..)
theorem top_join_no (hi : i ∉ C) (sent) {S B} {b : Below Γ} (h : ∀ c ∈ b.2.2.1.coins id, ¬ Takes c i S B.bare) :
    topHost ν C Qa (.inl (.ask i sent (.join id S B))) b = .pure (false, b) := by
  simp only [top_ask C Qa hi, asking]
  split_ifs
  · rw [lawWith_seq, low_take, take_no h, PMF.pure_map, PMF.pure_bind]
    exact PMF.pure_map ..
  · exact PMF.pure_map ..
theorem top_join_yes (hi : i ∉ C) (sent) {S B} {b : Below Γ} {c} (room : ∑ p ∈ insert (id, B) b.2.1.joins.toFinset, p.2.size ≤ Qa ∧ B.blocks ≠ 0 ∧ b.2.1.seats i id = none)
    (hc : b.2.2.1.coins id = some c) (h : Takes c i S B.bare) : topHost ν C Qa (.inl (.ask i sent (.join id S B))) b =
      (lawWith (lowL C) (padsL C id i S B.quartets) ({ b.2.2.1 with coins := update b.2.2.1.coins id (some (took c i)) }, b.2.2.2)).map fun r =>
        (true, b.1, b.2.1.seated i id (firstSeat S B (padWith 0 fun g => signed S i (r.1 g))), r.2) := by
  simp only [top_ask C Qa hi, asking, if_pos room]
  rw [lawWith_seq, low_take, take_yes hc h, PMF.pure_map, PMF.pure_bind]
  dsimp only
  rw [lawWith_seq, PMF.map_bind]
  simp only [lawWith_pure, PMF.pure_map]; rfl
theorem low_join_no (pair sent) {S B} (ρ : Rounds Γ) {b : Stand Γ × Game₁ Γ} (h : ∀ c ∈ b.1.ideal.1 id, ¬ Takes c i S B.bare) :
    lawWith (lowR ν C Qa Qs (some i)) (adapt true i pair sent (.inr (.join id S B)) ρ) b = .pure ((false, ρ), b) := by
  simp only [adapt]
  rw [lawWith_seq, lowR_run₂, take_no h, PMF.pure_map, PMF.pure_bind]; rfl
theorem low_join_yes (pair sent) {S B} (ρ : Rounds Γ) {b : Stand Γ × Game₁ Γ} {c} (hc : b.1.ideal.1 id = some c) (h : Takes c i S B.bare) :
    lawWith (lowR ν C Qa Qs (some i)) (adapt true i pair sent (.inr (.join id S B)) ρ) b =
      (lawWith (lowR ν C Qa Qs (some i)) (padsR id i pair S B.quartets)
        ({ b.1 with ideal := (update b.1.ideal.1 id (some (took c i)), b.1.ideal.2) }, b.2)).map fun r =>
          let pads := padWith 0 fun g => signed S i (r.1 g)
          ((true, update ρ id (some { set := S, order := B, coins := 0 + pads, pads, late := true })), r.2) := by
  simp only [adapt]
  rw [lawWith_seq, lowR_run₂, take_yes hc h, PMF.pure_map, PMF.pure_bind]
  dsimp only
  rw [lawWith_seq]; rfl

/-! ## The mask, the nodes and the secret -/
def firstLine (T : Point Γ → Option Dig) (i : Party Γ.ρ) (id : Sid) (B : ℕ) : PMF (Listed × Four × B32) :=
  (Common.unif Four).bind fun m => (Common.unif ((Fin B → Seed) × Seed)).bind fun y => (Common.unif B32).bind fun x =>
    (peek (T ((id, i), x)) (Common.unif Dig)).map fun d => (⟨List.ofFn y.1, y.2, d⟩, m, x)
theorem mem_firstLine {T : Point Γ → Option Dig} {B v} (h : v ∈ (firstLine T i id B).support) :
    v.1.nodes.length = B ∧ (T ((id, i), v.2.2) = none ∨ T ((id, i), v.2.2) = some v.1.commit) := by
  obtain ⟨m, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨y, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨x, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact ⟨List.length_ofFn, mem_peek hd⟩
theorem low_name {h : Name Γ} {a : LowSt Γ} (e : a.2.2.1.names h = none) : lawWith (lowL C) (sec (.make h)) a =
    (Common.unif B32).bind fun y => (peek (a.2.2.1.table (h, y)) (Common.unif Dig)).map fun d => (d, a.1, a.2.1, a.2.2.1.drawn h y d, a.2.2.2) := by
  rw [lowL_sec, secHost, ro_eq, e]
  simp only [peek, Option.elim_none, PMF.bind_map, PMF.map_bind, Function.comp, SecSt.read, ro_eq, PMF.map_comp]; rfl
theorem low_mask {a : LowSt Γ} (e : a.2.1.own (id, i) = none) : lawWith (lowL C) (coin (.touch i id i 0)) a =
    (Common.unif Four).map fun m => ((), a.1, { a.2.1 with own := update a.2.1.own (id, i) (some m) }, a.2.2) := by
  rw [lowL_coin]
  simp only [coinLayer, padCall]
  rw [lawWith_map, lawWith_call]
  simp only [base, padHost, if_true, ro_eq, e, peek, Option.elim_none, PMF.map_comp]; rfl
theorem top_enter (hi : i ∉ C) (sent) {b : Below Γ} {p} (hp : b.2.1.seats i id = some p) (zero : p.step = 0) (d : Drawn)
    (n₀ : b.2.2.2.1.own (id, i) = none) (n₁ : b.2.2.2.2.1.names (id, i) = none) :
    topHost ν C Qa (.inl (.ask i sent (.enter id d.leaves))) b = (firstLine b.2.2.2.2.1.table i id p.order.blocks).map fun x =>
      ((), b.1, b.2.1.entered i id (p.entered x.1 d), b.2.2.1, { b.2.2.2.1 with own := update b.2.2.2.1.own (id, i) (some x.2.1) },
        b.2.2.2.2.1.drawn (id, i) x.2.2 x.1.commit, b.2.2.2.2.2) := by
  simp only [top_ask C Qa hi, asking, Ask.pool, hp, if_pos zero, posting, board, Option.elim_some, firstLine]
  rw [lawWith_seq, low_mask n₀, PMF.bind_map, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun m => ?_)
  simp only [Function.comp, bind_map_left]
  rw [lawWith_sample_seq, PMF.bind_map, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun y => ?_)
  simp only [Function.comp]
  rw [lawWith_seq, low_name (by exact n₁), PMF.bind_bind, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun x => ?_)
  rw [PMF.bind_map, PMF.map_bind, PMF.map_comp]
  simp only [Function.comp, lawWith_pure, PMF.pure_map]; rfl
theorem low_enter (hi : i ∉ C) (pair sent) {ρ : Rounds Γ} {r} (hr : ρ id = some r) {b : Stand Γ × Game₁ Γ} {a : BaseSt Γ} (e : b.1.table = joined a) :
    lawWith (lowR ν C Qa Qs (some i)) (adapt true i pair sent (.inr (.enter id fun _ => none)) ρ) b = (firstLine a.2.1.table i id r.order.blocks).map fun x =>
      (((), update ρ id (some { r with step := 1, κ := 0, ν := x.2.1, secret := x.2.2, own := x.1 })),
        { b.1 with
          table := update b.1.table (.tossCommit id i x.2.2) (some x.1.commit), ideal := (b.1.ideal.1, rooted b.1.ideal.2 i id x.1) }, b.2) := by
  simp only [adapt, Ask.pool, hr, firstLine, lawWith_sample_seq, PMF.map_bind]
  refine congrArg _ (funext fun m => ?_)
  have post (κ t e) : lawWith (lowR ν C Qa Qs (some i)) (post₂ (.commit id r.order.blocks κ t e)) b = (Common.unif ((Fin r.order.blocks → Seed) × Seed)).map fun y =>
      ((List.ofFn y.1, y.2), { b.1 with ideal := (b.1.ideal.1, rooted b.1.ideal.2 i id ⟨List.ofFn y.1, y.2, 0⟩) }, b.2) := by
    refine (lawWith_call ..).trans ((congrArg (fun p => PMF.map _ (lawWith _ p _)) (if_pos ⟨i, rfl, hi⟩)).trans
      ((congrArg (PMF.map _) (law_call C _ b.1 b.2 (some i) (.inr (.inr (.commit id r.order.blocks 0 0 fun _ => none))))).trans ?_))
    simp only [ideal₂, board, Option.elim_some, PMF.map_comp]; rfl
  rw [lawWith_seq, post, PMF.bind_map]
  refine congrArg _ (funext fun y => ?_)
  simp only [Function.comp, lawWith_sample_seq]
  refine congrArg _ (funext fun x => ?_)
  rw [lawWith_seq, lowR_read (z := .tossCommit id i x) (o := a.2.1.table ((id, i), x)) (fun _ => rfl) (by exact congrFun e _), PMF.bind_map, PMF.map_comp]; rfl

/-! ## The step over the check -/
def listOf {N : ℕ} (d : Fin N → Entry × MeasureTheory.Measure (Vec 257)) : Drawn := padWith none fun n => some (d n)
def listing (key : Deal Γ.ρ) (i : Party Γ.ρ) (S : Finset (Party Γ.ρ)) (B : Order Γ) := each B.size fun _ => listed (Γ.Δ.shape B.row (Γ.Δ.rest key S i))
theorem control_join {σ : Type} (h : (x : Op Γ) → σ → PMF (x.Ans × σ)) (run S B) (l : Ledger Γ) (a : σ) :
    lawWith h (control k i run (.inr (.join id S B)) l) a = if l.pools id = none ∧ i ∈ S ∧ Γ.Δ.listed S B.row then (h (.join id S B) a).map fun r =>
      (if r.1 then (.done, Ledger.joined l id S B) else (.refused, l), r.2) else .pure ((.refused, l), a) := by
  simp only [control, op]
  split_ifs
  · rw [lawWith_call_seq]
    refine congrArg _ (funext fun r => ?_)
    rcases r with ⟨_ | _, r⟩ <;> rfl
  · rfl
theorem operate_join {σ : Type} (h : (x : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) → σ → PMF (Two (Hashes Γ) Ask.Ans x × σ)) (S B) (v : Vault Γ) (a : σ) :
    lawWith h (operate k i (.join id S B) v) a = (h (.inr (.join id S B)) a).bind fun r => if r.1 = true then
      (listing v.key i S B).bind fun d => (h (.inr (.enter id (listOf d).leaves)) r.2).map fun r' => ((true, Vault.filled v id (listOf d)), r'.2)
      else .pure ((false, v), r.2) := by
  simp only [operate, ask]
  rw [lawWith_call_seq]
  refine congrArg _ (funext fun r => ?_)
  split_ifs
  · rw [lawWith_sample_seq]; rfl
  · rfl
theorem check_join {run S B} {g : Game₁ Γ} {q : Pool Γ} (honest : ¬ g.1.log.Corrupt i)
    (cap : ∑ p ∈ insert (id, B) (joins g.1.log), p.2.size ≤ Qa) (free : (g.1.state i).2.1.pools id = none) (mem : i ∈ S) (ls : Γ.Δ.listed S B.row)
    (hq : poolFor g.1.shared (.join id S B) = some q) (hS : q.set = S) (hB : q.order = B) (new : i ∉ q.joined) (empty : q.entries i = none) :
    checkHost Qa Qs (.step i run (.inr (.join id S B))) g = (listing (g.1.state i).2.2.key i S B).map fun d =>
      (some (.done, []), ⟨g.1.log.add (.step i run (.inr (.join id S B)) .done []),
        update g.1.state i ((g.1.state i).1, Ledger.joined (g.1.state i).2.1 id S B, Vault.filled (g.1.state i).2.2 id (listOf d)),
        update g.1.shared id (some { q with joined := insert i q.joined, entries := update q.entries i (some (listOf d).leaves) })⟩, g.2) := by
  have e₁ : callG i (.inr (.join id S B)) (g.1.shared, g.2) =
      .pure (true, update g.1.shared id (some { q with joined := insert i q.joined }), g.2) := by
    simp only [callG_ask, check, hq, Option.elim_some, Pool.serve, hS, hB, mem, new, empty, not_false_eq_true, and_self, if_true, map_pure,
      lawWith_pure, PMF.pure_map]; rfl
  rw [check_step Qa Qs (run := run) (x := .inr (.join id S B)) ⟨honest, cap, by simp⟩, control_join, if_pos ⟨free, mem, ls⟩, opG, under, operate_join, e₁,
    PMF.pure_bind, if_pos rfl]
  simp only [PMF.map_bind]
  refine congrArg _ (funext fun d => ?_)
  simp only [Function.comp, callG_ask, check, poolFor, Ask.pool, update_self, Option.elim_some, Pool.serve, hS, mem, empty,
    and_self, if_true, map_pure, lawWith_pure, PMF.pure_map, update_idem]

end Glaze.Game.Joined.Hybrid
