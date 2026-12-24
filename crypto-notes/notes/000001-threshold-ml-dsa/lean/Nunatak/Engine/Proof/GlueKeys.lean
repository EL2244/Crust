import Nunatak.Engine.Proof.Glue
/-! # The engine without the slips on keys

The engine notes a slip on keys when a key of a hidden seed read so far meets one under which the forger called, or another
such key. A hook that reports no hidden keys never notes one. This file shows that the engine over a hook, with its slips on
keys dropped, runs as the engine over the same hook with no hidden keys reported. -/
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Nunatak.Engine
open Classical Common Function Nunatak.Protocol
variable {F : Field₂} {M : EtaMac} {W : World} {Q : Type} {R : Q → Type} {σ : Type}

/-- The state with its slips on keys dropped. -/
def RState.keyless (z : RState F M) : RState F M := { z with slips := z.slips.filter fun k => decide (k ≠ SlipKind.key) }
/-- The same hook, reporting no hidden keys. -/
def Hook.noKeys (h : Hook F M W Q R σ) : Hook F M W Q R σ := { h with hiddenKeys := fun _ => [] }

theorem RState.slip_eq (z : RState F M) (k : SlipKind) (b : Prop) :
    z.slip k b = { z with slips := z.slips ++ if b then [k] else [] } := by
  unfold RState.slip; split <;> simp
theorem filter_ite {α : Type} (p : α → Bool) (b : Prop) [Decidable b] (l₁ l₂ : List α) :
    (if b then l₁ else l₂).filter p = if b then l₁.filter p else l₂.filter p := by split <;> rfl
theorem keyless_keyless (z : RState F M) : z.keyless.keyless = z.keyless := by
  simp [RState.keyless, List.filter_filter]

section
variable (h : Hook F M W Q R σ)
theorem noKeys_run {α : Type} (p : Ask F M α) (s : σ) : h.noKeys.run p s = h.run p s := rfl
theorem noKeys_seeds (rq : Request) (sd : Sid) (s : σ) : h.noKeys.seeds rq sd s = h.seeds rq sd s := rfl

theorem keyless_seedsZ (c : Corruption) (rq : Request) (sd : Sid) (z : RState F M) (s : σ) :
    (fun r => (r.1, r.2.1.keyless, r.2.2)) <$> h.seedsZ c rq sd z s = h.noKeys.seedsZ c rq sd z.keyless s := by
  unfold Hook.seedsZ
  simp only [noKeys_seeds, map_bind, map_pure]
  refine bind_congr' _ fun r => ?_
  simp only [Hook.noKeys, RState.keyCheck, RState.known, RState.slip_eq, RState.keyless, List.filter_append, filter_ite,
    List.not_mem_nil, and_false, exists_false, List.nodup_nil, not_true_eq_false, or_false, if_false, List.filter_nil,
    List.append_nil, List.filter_cons, List.filter_singleton, ne_eq, reduceCtorEq, not_false_eq_true, decide_true,
    decide_false, Bool.false_eq_true, ite_self, List.filter_filter, Bool.and_self]
end

section
variable (h : Hook F M W Q R σ)
theorem noKeys_ora (y) (s : σ) : h.noKeys.ora y s = h.ora y s := rfl
theorem noKeys_sign (x) (s : σ) : h.noKeys.sign x s = h.sign x s := rfl
theorem noKeys_settle (sP rq sd) (z : RState F M) (s : σ) : h.noKeys.settle sP rq sd z s = h.settle sP rq sd z s := rfl
theorem noKeys_hiddenKeys (s : σ) : h.noKeys.hiddenKeys s = [] := rfl
theorem keyless_runs (z : RState F M) : z.keyless.runs = z.runs := rfl
/-- The bad event on the dealer's relations, as a function of the runs alone, which is all that it reads of the state. -/
def dealerBad (c : Corruption) (A : Mat) (runs : List (Run F M)) (seed : Piece → Sid → Seed F M) (rq : Request) (sd : Sid)
    (r : Run F M) (P : Part F M) : Prop :=
  falseDealerAt c A ⟨runs, [], [], [], [], [], [], [], [], []⟩ seed rq sd r P
theorem falseDealerAt_eq (c : Corruption) (A : Mat) (z : RState F M) (seed : Piece → Sid → Seed F M) (rq : Request)
    (sd : Sid) (r : Run F M) (P : Part F M) : falseDealerAt c A z seed rq sd r P = dealerBad c A z.runs seed rq sd r P := rfl
theorem keyless_failRun (z : RState F M) (i : ℕ) (r : Run F M) : (z.failRun i r).keyless = z.keyless.failRun i r := by
  unfold RState.failRun RState.keyless RState.drop RState.setRun; split <;> rfl

variable {h} {S' : (Piece → Sid → Seed F M) → Request → Sid → RState F M → σ → Prog Q R (σ × List ℕ)}
  (hS : ∀ sP rq sd z s, h.settle sP rq sd z s = S' sP rq sd z.keyless s)
include hS

set_option maxHeartbeats 4000000 in
theorem keyless_takeBody (z : RState F M) (A : Mat) (c : Corruption) (piece : Party → ModPair) (i : ℕ) (r : Run F M)
    (b : Body F) (s : σ) :
    (fun r => (r.1, r.2.1.keyless, r.2.2)) <$> z.takeBody h A c piece i r b s = z.keyless.takeBody h.noKeys A c piece i r b s := by
  unfold RState.takeBody
  repeat' (first
    | rfl
    | simp only [map_bind, map_pure, bind_map_left, bind_assoc, pure_bind, map_ite', Hook.seedsZ, noKeys_run, noKeys_seeds,
        noKeys_ora, noKeys_sign, noKeys_settle, noKeys_hiddenKeys, hS, RState.keyless, RState.slip_eq, RState.keyCheck,
        RState.known, RState.named, RState.reads, RState.setRun, RState.failRun, RState.drop, RState.keep, RState.join,
        RState.takes, RState.gOf, RState.ready, RState.clash, RState.seen, falseDealerAt_eq, List.filter_append, filter_ite,
        List.not_mem_nil, and_false, exists_false, List.nodup_nil, not_true_eq_false, or_false, if_false, List.filter_nil,
        List.append_nil, List.filter_cons, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, decide_false,
        Bool.false_eq_true, ite_self, List.filter_filter, Bool.and_self, List.append_assoc, decide_not, Bool.not_true,
        Bool.not_false, ite_true, ite_false]
    | (split <;> try simp only [*])
    | refine bind_congr' _ fun _ => ?_)

set_option maxHeartbeats 4000000 in
theorem keyless_start (A : Mat) (c : Corruption) (piece : Party → ModPair) (plan)
    (z : RState F M) (s : σ) :
    (fun r => (r.1, r.2.1.keyless, r.2.2)) <$> engine h A c piece (.inr (.start plan)) (z, s) =
      engine h.noKeys A c piece (.inr (.start plan)) (z.keyless, s) := by
  simp only [engine]
  repeat' (first
    | rfl
    | simp only [map_bind, map_pure, bind_map_left, bind_assoc, pure_bind, map_ite', Hook.seedsZ, noKeys_run, noKeys_seeds,
        noKeys_ora, noKeys_sign, noKeys_settle, noKeys_hiddenKeys, hS, RState.keyless, RState.slip_eq, RState.keyCheck,
        RState.known, RState.named, RState.reads, RState.setRun, RState.failRun, RState.drop, RState.keep, RState.join,
        RState.takes, RState.gOf, RState.ready, RState.clash, RState.seen, falseDealerAt_eq, List.filter_append, filter_ite,
        List.not_mem_nil, and_false, exists_false, List.nodup_nil, not_true_eq_false, or_false, if_false, List.filter_nil,
        List.append_nil, List.filter_cons, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, decide_false,
        Bool.false_eq_true, ite_self, List.filter_filter, Bool.and_self, List.append_assoc, decide_not, Bool.not_true,
        Bool.not_false, ite_true, ite_false]
    | (split <;> try simp only [*])
    | refine bind_congr' _ fun _ => ?_)

set_option maxHeartbeats 4000000 in
theorem keyless_join (A : Mat) (c : Corruption) (piece : Party → ModPair) (plan) (n₁)
    (z : RState F M) (s : σ) :
    (fun r => (r.1, r.2.1.keyless, r.2.2)) <$> engine h A c piece (.inr (.join plan n₁)) (z, s) =
      engine h.noKeys A c piece (.inr (.join plan n₁)) (z.keyless, s) := by
  simp only [engine]
  repeat' (first
    | rfl
    | simp only [map_bind, map_pure, bind_map_left, bind_assoc, pure_bind, map_ite', Hook.seedsZ, noKeys_run, noKeys_seeds,
        noKeys_ora, noKeys_sign, noKeys_settle, noKeys_hiddenKeys, hS, RState.keyless, RState.slip_eq, RState.keyCheck,
        RState.known, RState.named, RState.reads, RState.setRun, RState.failRun, RState.drop, RState.keep, RState.join,
        RState.takes, RState.gOf, RState.ready, RState.clash, RState.seen, falseDealerAt_eq, List.filter_append, filter_ite,
        List.not_mem_nil, and_false, exists_false, List.nodup_nil, not_true_eq_false, or_false, if_false, List.filter_nil,
        List.append_nil, List.filter_cons, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, decide_false,
        Bool.false_eq_true, ite_self, List.filter_filter, Bool.and_self, List.append_assoc, decide_not, Bool.not_true,
        Bool.not_false, ite_true, ite_false]
    | (split <;> try simp only [*])
    | refine bind_congr' _ fun _ => ?_)

set_option maxHeartbeats 4000000 in
theorem keyless_adopt (A : Mat) (c : Corruption) (piece : Party → ModPair) (i) (n₂)
    (z : RState F M) (s : σ) :
    (fun r => (r.1, r.2.1.keyless, r.2.2)) <$> engine h A c piece (.inr (.adopt i n₂)) (z, s) =
      engine h.noKeys A c piece (.inr (.adopt i n₂)) (z.keyless, s) := by
  simp only [engine]
  repeat' (first
    | rfl
    | simp only [map_bind, map_pure, bind_map_left, bind_assoc, pure_bind, map_ite', Hook.seedsZ, noKeys_run, noKeys_seeds,
        noKeys_ora, noKeys_sign, noKeys_settle, noKeys_hiddenKeys, hS, RState.keyless, RState.slip_eq, RState.keyCheck,
        RState.known, RState.named, RState.reads, RState.setRun, RState.failRun, RState.drop, RState.keep, RState.join,
        RState.takes, RState.gOf, RState.ready, RState.clash, RState.seen, falseDealerAt_eq, List.filter_append, filter_ite,
        List.not_mem_nil, and_false, exists_false, List.nodup_nil, not_true_eq_false, or_false, if_false, List.filter_nil,
        List.append_nil, List.filter_cons, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, decide_false,
        Bool.false_eq_true, ite_self, List.filter_filter, Bool.and_self, List.append_assoc, decide_not, Bool.not_true,
        Bool.not_false, ite_true, ite_false]
    | (split <;> try simp only [*])
    | refine bind_congr' _ fun _ => ?_)

set_option maxHeartbeats 4000000 in
theorem keyless_deal (A : Mat) (c : Corruption) (piece : Party → ModPair) (rq) (t₁) (t₂)
    (z : RState F M) (s : σ) :
    (fun r => (r.1, r.2.1.keyless, r.2.2)) <$> engine h A c piece (.inr (.deal rq t₁ t₂)) (z, s) =
      engine h.noKeys A c piece (.inr (.deal rq t₁ t₂)) (z.keyless, s) := by
  simp only [engine]
  repeat' (first
    | rfl
    | simp only [map_bind, map_pure, bind_map_left, bind_assoc, pure_bind, map_ite', Hook.seedsZ, noKeys_run, noKeys_seeds,
        noKeys_ora, noKeys_sign, noKeys_settle, noKeys_hiddenKeys, hS, RState.keyless, RState.slip_eq, RState.keyCheck,
        RState.known, RState.named, RState.reads, RState.setRun, RState.failRun, RState.drop, RState.keep, RState.join,
        RState.takes, RState.gOf, RState.ready, RState.clash, RState.seen, falseDealerAt_eq, List.filter_append, filter_ite,
        List.not_mem_nil, and_false, exists_false, List.nodup_nil, not_true_eq_false, or_false, if_false, List.filter_nil,
        List.append_nil, List.filter_cons, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, decide_false,
        Bool.false_eq_true, ite_self, List.filter_filter, Bool.and_self, List.append_assoc, decide_not, Bool.not_true,
        Bool.not_false, ite_true, ite_false]
    | (split <;> try simp only [*])
    | refine bind_congr' _ fun _ => ?_)

set_option maxHeartbeats 4000000 in
theorem keyless_part (A : Mat) (c : Corruption) (piece : Party → ModPair) (i) (x) (mac)
    (z : RState F M) (s : σ) :
    (fun r => (r.1, r.2.1.keyless, r.2.2)) <$> engine h A c piece (.inr (.part i x mac)) (z, s) =
      engine h.noKeys A c piece (.inr (.part i x mac)) (z.keyless, s) := by
  cases x <;> simp only [engine] <;>
  repeat' (first
    | rfl
    | simp only [map_bind, map_pure, bind_map_left, bind_assoc, pure_bind, map_ite', Hook.seedsZ, noKeys_run, noKeys_seeds,
        noKeys_ora, noKeys_sign, noKeys_settle, noKeys_hiddenKeys, hS, RState.keyless, RState.slip_eq, RState.keyCheck,
        RState.known, RState.named, RState.reads, RState.setRun, RState.failRun, RState.drop, RState.keep, RState.join,
        RState.takes, RState.gOf, RState.ready, RState.clash, RState.seen, falseDealerAt_eq, List.filter_append, filter_ite,
        List.not_mem_nil, and_false, exists_false, List.nodup_nil, not_true_eq_false, or_false, if_false, List.filter_nil,
        List.append_nil, List.filter_cons, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, decide_false,
        Bool.false_eq_true, ite_self, List.filter_filter, Bool.and_self, List.append_assoc, decide_not, Bool.not_true,
        Bool.not_false, ite_true, ite_false]
    | (split <;> try simp only [*])
    | refine bind_congr' _ fun _ => ?_)

set_option maxHeartbeats 4000000 in
theorem keyless_spoil (A : Mat) (c : Corruption) (piece : Party → ModPair) (i)
    (z : RState F M) (s : σ) :
    (fun r => (r.1, r.2.1.keyless, r.2.2)) <$> engine h A c piece (.inr (.spoil i)) (z, s) =
      engine h.noKeys A c piece (.inr (.spoil i)) (z.keyless, s) := by
  simp only [engine]
  repeat' (first
    | rfl
    | simp only [map_bind, map_pure, bind_map_left, bind_assoc, pure_bind, map_ite', Hook.seedsZ, noKeys_run, noKeys_seeds,
        noKeys_ora, noKeys_sign, noKeys_settle, noKeys_hiddenKeys, hS, RState.keyless, RState.slip_eq, RState.keyCheck,
        RState.known, RState.named, RState.reads, RState.setRun, RState.failRun, RState.drop, RState.keep, RState.join,
        RState.takes, RState.gOf, RState.ready, RState.clash, RState.seen, falseDealerAt_eq, List.filter_append, filter_ite,
        List.not_mem_nil, and_false, exists_false, List.nodup_nil, not_true_eq_false, or_false, if_false, List.filter_nil,
        List.append_nil, List.filter_cons, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, decide_false,
        Bool.false_eq_true, ite_self, List.filter_filter, Bool.and_self, List.append_assoc, decide_not, Bool.not_true,
        Bool.not_false, ite_true, ite_false]
    | (split <;> try simp only [*])
    | refine bind_congr' _ fun _ => ?_)

set_option maxHeartbeats 4000000 in
theorem keyless_view (A : Mat) (c : Corruption) (piece : Party → ModPair) (i)
    (z : RState F M) (s : σ) :
    (fun r => (r.1, r.2.1.keyless, r.2.2)) <$> engine h A c piece (.inr (.view i)) (z, s) =
      engine h.noKeys A c piece (.inr (.view i)) (z.keyless, s) := by
  simp only [engine]
  repeat' (first
    | rfl
    | simp only [map_bind, map_pure, bind_map_left, bind_assoc, pure_bind, map_ite', Hook.seedsZ, noKeys_run, noKeys_seeds,
        noKeys_ora, noKeys_sign, noKeys_settle, noKeys_hiddenKeys, hS, RState.keyless, RState.slip_eq, RState.keyCheck,
        RState.known, RState.named, RState.reads, RState.setRun, RState.failRun, RState.drop, RState.keep, RState.join,
        RState.takes, RState.gOf, RState.ready, RState.clash, RState.seen, falseDealerAt_eq, List.filter_append, filter_ite,
        List.not_mem_nil, and_false, exists_false, List.nodup_nil, not_true_eq_false, or_false, if_false, List.filter_nil,
        List.append_nil, List.filter_cons, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, decide_false,
        Bool.false_eq_true, ite_self, List.filter_filter, Bool.and_self, List.append_assoc, decide_not, Bool.not_true,
        Bool.not_false, ite_true, ite_false]
    | (split <;> try simp only [*])
    | refine bind_congr' _ fun _ => ?_)

set_option maxHeartbeats 4000000 in
theorem keyless_onlineKey (A : Mat) (c : Corruption) (piece : Party → ModPair) (i)
    (z : RState F M) (s : σ) :
    (fun r => (r.1, r.2.1.keyless, r.2.2)) <$> engine h A c piece (.inr (.onlineKey i)) (z, s) =
      engine h.noKeys A c piece (.inr (.onlineKey i)) (z.keyless, s) := by
  simp only [engine]
  repeat' (first
    | rfl
    | simp only [map_bind, map_pure, bind_map_left, bind_assoc, pure_bind, map_ite', Hook.seedsZ, noKeys_run, noKeys_seeds,
        noKeys_ora, noKeys_sign, noKeys_settle, noKeys_hiddenKeys, hS, RState.keyless, RState.slip_eq, RState.keyCheck,
        RState.known, RState.named, RState.reads, RState.setRun, RState.failRun, RState.drop, RState.keep, RState.join,
        RState.takes, RState.gOf, RState.ready, RState.clash, RState.seen, falseDealerAt_eq, List.filter_append, filter_ite,
        List.not_mem_nil, and_false, exists_false, List.nodup_nil, not_true_eq_false, or_false, if_false, List.filter_nil,
        List.append_nil, List.filter_cons, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, decide_false,
        Bool.false_eq_true, ite_self, List.filter_filter, Bool.and_self, List.append_assoc, decide_not, Bool.not_true,
        Bool.not_false, ite_true, ite_false]
    | (split <;> try simp only [*])
    | refine bind_congr' _ fun _ => ?_)

set_option maxHeartbeats 4000000 in
theorem keyless_body (A : Mat) (c : Corruption) (piece : Party → ModPair) (i) (b)
    (z : RState F M) (s : σ) :
    (fun r => (r.1, r.2.1.keyless, r.2.2)) <$> engine h A c piece (.inr (.body i b)) (z, s) =
      engine h.noKeys A c piece (.inr (.body i b)) (z.keyless, s) := by
  simp only [engine]
  rw [keyless_runs]
  repeat' (first
    | rfl
    | simp only [map_bind, map_pure, map_ite', keyless_takeBody hS, keyless_runs, keyless_failRun, Functor.map_map]
    | (split <;> try simp only [*]))

set_option maxHeartbeats 4000000 in
theorem keyless_relay (A : Mat) (c : Corruption) (piece : Party → ModPair) (i)
    (z : RState F M) (s : σ) :
    (fun r => (r.1, r.2.1.keyless, r.2.2)) <$> engine h A c piece (.inr (.relay i)) (z, s) =
      engine h.noKeys A c piece (.inr (.relay i)) (z.keyless, s) := by
  simp only [engine]
  rw [keyless_runs]
  repeat' (first
    | rfl
    | simp only [map_bind, map_pure, map_ite', keyless_takeBody hS, keyless_runs, keyless_failRun, Functor.map_map]
    | (split <;> try simp only [*]))

set_option maxHeartbeats 4000000 in
/-- **The engine without slips on keys.** Each ask of the engine over a hook, with the slips on keys dropped from its state,
is the same ask over the hook that reports no hidden keys, from the state with those slips dropped. -/
theorem keyless_step (A : Mat) (c : Corruption) (piece : Party → ModPair) (q : (W.Q ⊕ Call F M) ⊕ RAsk F M)
    (z : RState F M) (s : σ) :
    (fun r => (r.1, r.2.1.keyless, r.2.2)) <$> engine h A c piece q (z, s) = engine h.noKeys A c piece q (z.keyless, s) := by
  rcases q with y | q
  · simp only [engine, map_bind, map_pure, noKeys_ora, noKeys_hiddenKeys]
    refine bind_congr' _ fun a => ?_
    rcases y with y | y
    · simp only [map_bind, map_pure, bind_map_left, bind_assoc, pure_bind, map_ite', Hook.seedsZ, noKeys_run, noKeys_seeds,
        noKeys_ora, noKeys_sign, noKeys_settle, noKeys_hiddenKeys, hS, RState.keyless, RState.slip_eq, RState.keyCheck,
        RState.known, RState.named, RState.reads, RState.setRun, RState.failRun, RState.drop, RState.keep, RState.join,
        RState.takes, RState.gOf, RState.ready, RState.clash, RState.seen, falseDealerAt_eq, List.filter_append, filter_ite,
        List.not_mem_nil, and_false, exists_false, List.nodup_nil, not_true_eq_false, or_false, if_false, List.filter_nil,
        List.append_nil, List.filter_cons, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, decide_false,
        Bool.false_eq_true, ite_self, List.filter_filter, Bool.and_self, List.append_assoc, decide_not, Bool.not_true,
        Bool.not_false, ite_true, ite_false]
    · cases y <;>
      repeat' (first
        | rfl
        | simp only [map_bind, map_pure, bind_map_left, bind_assoc, pure_bind, map_ite', Hook.seedsZ, noKeys_run, noKeys_seeds,
            noKeys_ora, noKeys_sign, noKeys_settle, noKeys_hiddenKeys, hS, RState.keyless, RState.slip_eq, RState.keyCheck,
            RState.known, RState.named, RState.reads, RState.setRun, RState.failRun, RState.drop, RState.keep, RState.join,
            RState.takes, RState.gOf, RState.ready, RState.clash, RState.seen, falseDealerAt_eq, List.filter_append, filter_ite,
            List.not_mem_nil, and_false, exists_false, List.nodup_nil, not_true_eq_false, or_false, if_false, List.filter_nil,
            List.append_nil, List.filter_cons, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, decide_false,
            Bool.false_eq_true, ite_self, List.filter_filter, Bool.and_self, List.append_assoc, decide_not, Bool.not_true,
            Bool.not_false, ite_true, ite_false]
        | (split <;> try simp only [*])
        | refine bind_congr' _ fun _ => ?_)
  cases q
  case sign x =>
    cases x <;> simp only [engine, map_pure, Functor.map_map, noKeys_sign]
  all_goals first
    | apply keyless_start hS | apply keyless_join hS | apply keyless_adopt hS | apply keyless_deal hS
    | apply keyless_part hS | apply keyless_body hS | apply keyless_relay hS | apply keyless_spoil hS
    | apply keyless_view hS | apply keyless_onlineKey hS
end
end Nunatak.Engine
