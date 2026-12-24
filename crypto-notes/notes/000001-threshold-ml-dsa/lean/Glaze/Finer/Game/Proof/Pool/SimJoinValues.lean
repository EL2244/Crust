import Glaze.Finer.Game.Proof.Pool.SimJoinPads
import Glaze.Finer.Game.Proof.Pool.SimJoinEnter
-- A copy of `Glaze.Game.Proof.Pool.SimJoinValues` for cells of 11 bits and more signers.
/-! # The values of the calls in a step that joins a pool -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {Qa Qs Qr : ℕ} {k : Public} {i : Party Γ.ρ} {id : B32}

/-! ## The coins -/
theorem take_yes {bad} {z : Ideal Γ} {c : Coins Γ} (hc : z.coins id = some c) (mem : i ∈ c.set) (new : i ∉ c.taken) :
    ideal₂ bad (some i) (.take id c.set c.blocks) z =
      (peek c.shares c.deal).map fun u => (some (u · i), { z with coins := update z.coins id (some (took c i u)) }) := by
  simp only [ideal₂, hc, mem, new, not_false_eq_true, and_self, if_true]; rfl
theorem take_no {bad S B} {z : Ideal Γ} (h : ∀ c ∈ z.coins id, ¬ (c.set = S ∧ c.blocks = B ∧ i ∈ S ∧ i ∉ c.taken)) :
    ideal₂ bad (some i) (.take id S B) z = .pure (none, z) := by
  rcases e : z.coins id with _ | c <;> simp only [ideal₂, e]
  · rfl
  · rw [if_neg (h c e)]; rfl
theorem mem_deal {c : Coins Γ} {u} (h : u ∈ c.deal.support) : ∀ n < c.blocks * Γ.ρ.K, ∀ l, l ≠ c.last → u n l = c.named n l := by
  obtain ⟨x, -, e⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain rfl := (PMF.mem_support_pure_iff ..).1 e
  intro n hn l hl
  simp [hn, hl]
theorem low_take (S B) (a : LowSt Γ) : lawWith (lowL C) (coin (.take i id S B)) a =
    (ideal₂ (· ∈ C) (some i) (.take id S B) { coins := a.1.coins }).map fun r =>
      (r.1.map fun u => if i ∈ C then u else 0, { a.1 with coins := r.2.coins }, a.2) := by
  rw [lowL_coin]; simp only [coinLayer]; rw [lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
/-- The cap on attempts does not bind. -/
abbrev Room (Qa Qr : ℕ) (l : List (B32 × ℕ)) (id : B32) (B : ℕ) (Γ : Setting) : Prop :=
  ∑ p ∈ insert (id, B) l.toFinset, p.2 * Γ.ρ.K ≤ Qa ∧ l.length < Qr
def knownOf (i : Party Γ.ρ) (S : Finset (Party Γ.ρ)) {N : ℕ} (r : Fin N → Party Γ.ρ → Coin) (n : ℕ) : Coin :=
  if h : n < N then signed S i (r ⟨n, h⟩) else 0
theorem top_join_no (hi : i ∉ C) (sent) {S B} {b : Below Γ} (room : Room Qa Qr b.2.1.joins id B Γ)
    (h : ∀ c ∈ b.2.2.1.coins id, ¬ (c.set = S ∧ c.blocks = B ∧ i ∈ S ∧ i ∉ c.taken)) :
    topHost C Qa Qr (.inl (.ask i sent (.join id S B))) b = .pure (false, b) := by
  simp only [top_ask C Qa Qr hi, asking, if_pos room]
  rw [lawWith_seq, low_take, take_no h, PMF.pure_map, PMF.pure_bind]
  exact PMF.pure_map ..
theorem top_join_yes (hi : i ∉ C) (sent) {b : Below Γ} {c} (room : Room Qa Qr b.2.1.joins id c.blocks Γ) (hc : b.2.2.1.coins id = some c)
    (mem : i ∈ c.set) (new : i ∉ c.taken) : topHost C Qa Qr (.inl (.ask i sent (.join id c.set c.blocks))) b =
      (peek c.shares c.deal).bind fun u => (lawWith (lowL C) (padsL C id i c.set (c.blocks * Γ.ρ.K))
        ({ b.2.2.1 with coins := update b.2.2.1.coins id (some (took c i u)) }, b.2.2.2)).map fun r =>
          (true, b.1, b.2.1.seated i id c (knownOf i c.set r.1), r.2) := by
  simp only [top_ask C Qa Qr hi, asking, if_pos room]
  rw [lawWith_seq, low_take, take_yes hc mem new, PMF.map_comp, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun u => ?_)
  simp only [Function.comp, Option.map_some]
  rw [lawWith_seq, PMF.map_bind]
  simp only [lawWith_pure, PMF.pure_map]; rfl
theorem low_join_no (pair sent) {S B} (ρ : Rounds Γ) {b : Stand Γ × Game₁ Γ}
    (h : ∀ c ∈ b.1.ideal.coins id, ¬ (c.set = S ∧ c.blocks = B ∧ i ∈ S ∧ i ∉ c.taken)) :
    lawWith (lowR C Qa Qs (some i)) (adapt i pair sent (.inr (.join id S B)) ρ) b = .pure ((false, ρ), b) := by
  simp only [adapt]
  rw [lawWith_seq, lowR_ask₂, take_no h, PMF.pure_map, PMF.pure_bind]; rfl
theorem low_join_yes (pair sent) (ρ : Rounds Γ) {b : Stand Γ × Game₁ Γ} {c} (hc : b.1.ideal.coins id = some c) (mem : i ∈ c.set)
    (new : i ∉ c.taken) : lawWith (lowR C Qa Qs (some i)) (adapt i pair sent (.inr (.join id c.set c.blocks)) ρ) b =
      (peek c.shares c.deal).bind fun u => (lawWith (lowR C Qa Qs (some i)) (padsR id i pair c.set (c.blocks * Γ.ρ.K))
        ({ b.1 with ideal := { b.1.ideal with coins := update b.1.ideal.coins id (some (took c i u)) } }, b.2)).map fun r =>
          ((true, update ρ id (some { set := c.set, size := c.blocks * Γ.ρ.K, coins := fun n =>
            if h : n < c.blocks * Γ.ρ.K then u n i + signed c.set i (r.1 ⟨n, h⟩) else 0 })), r.2) := by
  simp only [adapt]
  rw [lawWith_seq, lowR_ask₂, take_yes hc mem new, PMF.map_comp, PMF.bind_map]
  refine congrArg _ (funext fun u => ?_)
  simp only [Function.comp]
  rw [lawWith_seq]; rfl

/-! ## The root and the two secrets -/
def firstLine (T : Point Γ → Option Dig) (i : Party Γ.ρ) (id : B32) : PMF (Line × B32 × B32) :=
  (Common.unif Dig).bind fun root => (Common.unif B32).bind fun x₀ => (Common.unif B32).bind fun x₁ =>
    (peek (T ((0, id, i), 0, x₀)) (Common.unif Dig)).bind fun d₀ => (peek (T ((1, id, i), 0, x₁)) (Common.unif Dig)).map fun d₁ =>
      ((root, d₀, d₁), x₀, x₁)
theorem low_make {h : Name Γ} (x) {a : LowSt Γ} (e : a.2.2.1.names h = none) : lawWith (lowL C) (sec (.make h x)) a =
    (Common.unif B32).bind fun y => (peek (a.2.2.1.table (h, x, y)) (Common.unif Dig)).map fun d => (d, a.1, a.2.1,
      { a.2.2.1 with names := update a.2.2.1.names h (some y), table := update a.2.2.1.table (h, x, y) (some d),
                     made := update a.2.2.1.made h (some (x, d)) }, a.2.2.2) := by
  rw [lowL_sec, secHost, ro_eq, e]
  simp only [peek, Option.elim_none, PMF.bind_map, PMF.map_bind, Function.comp, ro_eq, PMF.map_comp]; rfl
theorem top_enter (hi : i ∉ C) (sent) {b : Below Γ} {p} (hp : b.2.1.seats i id = some p) (zero : p.step = 0) (d : Listed)
    (n₀ : b.2.2.2.2.1.names (0, id, i) = none) (n₁ : b.2.2.2.2.1.names (1, id, i) = none) :
    topHost C Qa Qr (.inl (.ask i sent (.enter id fun n => (d n).map (·.1)))) b = (firstLine b.2.2.2.2.1.table i id).map fun x =>
      ((), b.1, { b.2.1.sit i id (p.entered x.1 d) with
        board := Ideal.rooted b.2.1.board i id x.1.1, clash := b.2.1.clash ∨ b.2.1.board.bound (id, i, x.1.1) ≠ none },
        b.2.2.1, b.2.2.2.1, b.2.2.2.2.1.drawn i id x.2.1 x.2.2 x.1.2.1 x.1.2.2, b.2.2.2.2.2) := by
  simp only [top_ask C Qa Qr hi, asking, Ask.pool, hp, if_pos zero, ideal₂, Option.elim_some, firstLine]
  rw [lawWith_sample_seq, PMF.bind_map, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun root => ?_)
  simp only [Function.comp]
  rw [lawWith_seq, low_make _ n₀, PMF.bind_bind, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun x₀ => ?_)
  rw [PMF.bind_comm, PMF.bind_map, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun d₀ => ?_)
  simp only [Function.comp]
  rw [lawWith_seq, low_make _ (by simpa using n₁), PMF.bind_bind, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun x₁ => ?_)
  rw [PMF.bind_map, PMF.map_bind, PMF.map_comp]
  simp only [Function.comp, lawWith_pure, PMF.pure_map]
  rw [update_of_ne (by simp)]; rfl
theorem low_enter (pair sent) {ρ : Rounds Γ} {r} (hr : ρ id = some r) {b : Stand Γ × Game₁ Γ} {a : BaseSt Γ} (e : b.1.table = joined a) :
    lawWith (lowR C Qa Qs (some i)) (adapt i pair sent (.inr (.enter id fun _ => none)) ρ) b = (firstLine a.2.1.table i id).map fun x =>
      (((), update ρ id (some { r with step := 1, own := x.1, secret := x.2.1, checkSecret := x.2.2 })),
        { b.1 with
          table := update (update b.1.table (.tossCommit id i x.2.1) (some x.1.2.1)) (.checkCommit id i x.2.2) (some x.1.2.2)
          ideal := Ideal.rooted b.1.ideal i id x.1.1 }, b.2) := by
  simp only [adapt, Ask.pool, hr, firstLine]
  rw [lawWith_seq, lowR_ask₂]
  simp only [ideal₂, Option.elim_some, PMF.map_comp, PMF.bind_map, PMF.map_bind, lawWith_sample_seq]
  refine congrArg _ (funext fun root => ?_)
  simp only [Function.comp_apply]
  refine congrArg _ (funext fun x₀ => congrArg _ (funext fun x₁ => ?_))
  rw [lawWith_seq, lowR_ora₂]
  simp only [below]
  rw [law_read, PMF.map_comp, PMF.bind_map, e]
  refine congrArg _ (funext fun d₀ => ?_)
  simp only [Function.comp]
  rw [lawWith_seq, lowR_ora₂]
  simp only [below]
  rw [law_read, PMF.map_comp, PMF.bind_map]
  simp only [update_of_ne (show Ora₂.checkCommit id i x₁ ≠ .tossCommit id i x₀ by simp)]; rfl

/-! ## The step over the check -/
def listOf {N : ℕ} (d : Fin N → Entry × MeasureTheory.Measure (Vec 257)) : Listed := fun n => if h : n < N then some (d ⟨n, h⟩) else none
abbrev Listed.Fit (d : Listed) : Prop := ∀ n, ∀ e ∈ d n, e.1.Fits
def listing (key : Deal Γ.ρ) (i : Party Γ.ρ) (S : Finset (Party Γ.ρ)) (N : ℕ) := each N fun _ => listed (Γ.Δ.shape (Γ.Δ.rest key S i))
theorem control_join {σ : Type} (h : (x : Op Γ) → σ → PMF (x.Ans × σ)) (run S B) (l : Ledger Γ) (a : σ) :
    lawWith h (control k i run (.inr (.join id S B)) l) a = if l.pools id = none ∧ i ∈ S ∧ Γ.Δ.listed S then (h (.join id S B) a).map fun r =>
      (if r.1 then (.done, Ledger.joined l id S B) else (.refused, l), r.2) else .pure ((.refused, l), a) := by
  simp only [control, op]
  split_ifs
  · rw [lawWith_call_seq]
    refine congrArg _ (funext fun r => ?_)
    rcases r with ⟨_ | _, r⟩ <;> rfl
  · rfl
theorem operate_join {σ : Type} (h : (x : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) → σ → PMF (Two (Hashes Γ) Ask.Ans x × σ)) (S B) (v : Vault Γ) (a : σ) :
    lawWith h (operate k i (.join id S B) v) a = (h (.inr (.join id S B)) a).bind fun r => if r.1 = true then
      (listing v.key i S (B * Γ.ρ.K)).bind fun d => if (listOf d).Fit then
        (h (.inr (.enter id fun n => (listOf d n).map (·.1))) r.2).map fun r' => ((true, Vault.filled v id (listOf d)), r'.2)
      else .pure ((false, v), r.2) else .pure ((false, v), r.2) := by
  simp only [operate, ask]
  rw [lawWith_call_seq]
  refine congrArg _ (funext fun r => ?_)
  split_ifs
  · rw [lawWith_sample_seq]
    refine congrArg _ (funext fun d => ?_)
    by_cases f : (listOf d).Fit
    · rw [if_pos f, if_pos (by exact f)]; rfl
    · rw [if_neg f, if_neg (by exact f)]; rfl
  · rfl
theorem check_join {run S B} {g : Game₁ Γ} {q : Pool Γ} (honest : ¬ g.1.log.Corrupt i)
    (cap : ∑ p ∈ insert (id, B) (joins g.1.log), p.2 * Γ.ρ.K ≤ Qa) (free : (g.1.state i).2.1.pools id = none) (mem : i ∈ S) (ls : Γ.Δ.listed S)
    (hq : poolFor g.1.shared (.join id S B) = some q) (hS : q.set = S) (hB : q.blocks = B) (new : i ∉ q.joined) (empty : q.entries i = none) :
    checkHost Qa Qs (.step i run (.inr (.join id S B))) g = (listing (g.1.state i).2.2.key i S (B * Γ.ρ.K)).map fun d =>
      let z := update g.1.shared id (some { q with joined := insert i q.joined })
      if (listOf d).Fit then (some (.done, []), ⟨g.1.log.add (.step i run (.inr (.join id S B)) .done []),
        update g.1.state i ((g.1.state i).1, Ledger.joined (g.1.state i).2.1 id S B, Vault.filled (g.1.state i).2.2 id (listOf d)),
        update z id (some { q with joined := insert i q.joined, entries := update q.entries i (some fun n => (listOf d n).map (·.1)) })⟩, g.2)
      else (some (.refused, []), ⟨g.1.log.add (.step i run (.inr (.join id S B)) .refused []), g.1.state, z⟩, g.2) := by
  have e₁ : callG i (.inr (.join id S B)) (g.1.shared, g.2) =
      .pure (true, update g.1.shared id (some { q with joined := insert i q.joined }), g.2) := by
    simp only [callG_ask, check, hq, Option.elim_some, Pool.serve, hS, hB, mem, new, not_false_eq_true, and_self, if_true, map_pure,
      lawWith_pure, PMF.pure_map]; rfl
  rw [check_step Qa Qs (run := run) (x := .inr (.join id S B)) ⟨honest, cap, by simp⟩, control_join, if_pos ⟨free, mem, ls⟩, opG, under, operate_join, e₁, PMF.pure_bind, if_pos rfl]
  simp only [PMF.map_bind]
  refine congrArg _ (funext fun d => ?_)
  by_cases f : (listOf d).Fit
  · simp only [if_pos f, Function.comp, callG_ask, check, poolFor, Ask.pool, update_self, Option.elim_some, Pool.serve, mem_insert_self, empty,
      and_self, if_true, map_pure, lawWith_pure, PMF.pure_map]
  · simp only [if_neg f, Function.comp, PMF.pure_map]
    simp

end Glaze.Game.Hybrid
