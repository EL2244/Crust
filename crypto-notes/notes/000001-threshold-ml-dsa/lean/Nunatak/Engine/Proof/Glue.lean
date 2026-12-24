import Nunatak.Engine.Statement.Sim
import Common.Tools.Prog
/-! # Two hooks that give the engine one run

The engine of `Statement.Real` runs over a hook. This file shows that two hooks give the engine one run when the first
hook, with its calls answered by a host `K` below it, does what the second hook does, read through a map of states. The
proofs of the two ends of the PRF term use it twice: once to answer the calls for the hidden seeds by the PRF under fixed keys,
and once to answer them by a table of random seeds. -/
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Nunatak.Engine
open Classical Common Function Nunatak.Protocol
variable {F : Field₂} {M : EtaMac} {W : World} {Q₁ Q₂ : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {σ₁ σ₂ τ : Type}

/-- A result with a state of the second hook, as a result with the two states of the first hook and the host below it. -/
def up (abs : σ₂ → σ₁ × τ) {α : Type} (r : α × σ₂) : (α × σ₁) × τ := ((r.1, (abs r.2).1), (abs r.2).2)
/-- The same for a result with the engine's state and the second hook's state. -/
def up2 (abs : σ₂ → σ₁ × τ) {α β : Type} (r : α × β × σ₂) : (α × β × σ₁) × τ := ((r.1, r.2.1, (abs r.2.2).1), (abs r.2.2).2)

/-- The first hook, with its calls answered by `K`, does what the second hook does, read through `abs`. -/
structure Follows (h₁ : Hook F M W Q₁ R₁ σ₁) (h₂ : Hook F M W Q₂ R₂ σ₂) (K : (x : Q₁) → τ → Prog Q₂ R₂ (R₁ x × τ))
    (abs : σ₂ → σ₁ × τ) : Prop where
  ora : ∀ y s, (h₁.ora y (abs s).1).serve K (abs s).2 = up abs <$> h₂.ora y s
  hiddenKeys : ∀ s, h₁.hiddenKeys (abs s).1 = h₂.hiddenKeys s
  src : ∀ p rq sd s, (h₁.src p rq sd (abs s).1).serve K (abs s).2 = up abs <$> h₂.src p rq sd s
  sign : ∀ x s, (h₁.sign x (abs s).1).serve K (abs s).2 = up abs <$> h₂.sign x s
  settle : ∀ sP rq sd z s, (h₁.settle sP rq sd z (abs s).1).serve K (abs s).2 =
    (fun r => (((abs r.1).1, r.2), (abs r.1).2)) <$> h₂.settle sP rq sd z s

theorem map_ite' {Q : Type} {R : Q → Type} {α β : Type} (f : α → β) (c : Prop) [Decidable c] (a b : Prog Q R α) :
    f <$> (if c then a else b) = if c then f <$> a else f <$> b := by split <;> rfl

section
variable {h₁ : Hook F M W Q₁ R₁ σ₁} {h₂ : Hook F M W Q₂ R₂ σ₂} {K : (x : Q₁) → τ → Prog Q₂ R₂ (R₁ x × τ)}
  {abs : σ₂ → σ₁ × τ}

theorem Follows.run (S : Follows h₁ h₂ K abs) {α : Type} (p : Ask F M α) (s : σ₂) :
    (h₁.run p (abs s).1).serve K (abs s).2 = up abs <$> h₂.run p s := by
  unfold Hook.run
  rw [serve_serve_pair]
  have e := serve_abs (h := fun y s => h₂.ora (Sum.inr y) s)
    (h' := fun x (u : σ₁ × τ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (h₁.ora (Sum.inr x) u.1).serve K u.2) abs
    (fun x s => by simp only [S.ora, up, Functor.map_map]) p s
  rw [Prod.mk.eta, ← e, Functor.map_map]
  rfl

theorem Follows.fetch (S : Follows h₁ h₂ K abs) (p : Party) (rq : Request) (sd : Sid) (s : σ₂) :
    (h₁.fetch p rq sd (abs s).1).serve K (abs s).2 = up abs <$> h₂.fetch p rq sd s := by
  have fold : ∀ (l : List (Sid × Fin cap)) (acc : List (Sid × Seed F M)) (s : σ₂),
      (l.foldlM (fun (acc : List (Sid × Seed F M) × σ₁) (x : Sid × Fin cap) => do
        let (v, s) ← h₁.src p none x.1 acc.2
        pure (acc.1 ++ [(x.1, v)], s)) (acc, (abs s).1)).serve K (abs s).2 =
      up abs <$> l.foldlM (fun (acc : List (Sid × Seed F M) × σ₂) (x : Sid × Fin cap) => do
        let (v, s) ← h₂.src p none x.1 acc.2
        pure (acc.1 ++ [(x.1, v)], s)) (acc, s) := by
    intro l
    induction l with
    | nil => intro acc s; simp only [List.foldlM_nil, serve_pure, map_pure, up]
    | cons x l ih =>
      intro acc s
      simp only [List.foldlM_cons, serve_seq, S.src, bind_map_left, map_bind, bind_assoc, pure_bind, serve_pure, pure_bind, up]
      refine congrArg _ (funext fun r => ?_)
      exact ih _ r.2
  unfold Hook.fetch
  simp only [serve_seq, S.src, bind_map_left, map_bind, bind_assoc, pure_bind, up]
  refine congrArg _ (funext fun r => ?_)
  rw [fold]
  simp only [bind_map_left, map_bind, bind_assoc, pure_bind, serve_pure, map_pure, up]

theorem Follows.seeds (S : Follows h₁ h₂ K abs) (rq : Request) (sd : Sid) (s : σ₂) :
    (h₁.seeds rq sd (abs s).1).serve K (abs s).2 = up abs <$> h₂.seeds rq sd s := by
  unfold Hook.seeds
  simp only [serve_seq, S.fetch, bind_map_left, map_bind, bind_assoc, pure_bind, serve_pure, map_pure, up]

theorem Follows.seedsZ (S : Follows h₁ h₂ K abs) (c : Corruption) (rq : Request) (sd : Sid) (z : RState F M) (s : σ₂) :
    (h₁.seedsZ c rq sd z (abs s).1).serve K (abs s).2 = up2 abs <$> h₂.seedsZ c rq sd z s := by
  unfold Hook.seedsZ
  simp only [serve_seq, S.seeds, bind_map_left, map_bind, bind_assoc, pure_bind, serve_pure, map_pure, up, up2, S.hiddenKeys]
end
theorem bind_congr' {Q : Type} {R : Q → Type} {α β : Type} (p : Prog Q R α) {f g : α → Prog Q R β} (e : ∀ a, f a = g a) :
    p >>= f = p >>= g := congrArg _ (funext e)

section
variable {h₁ : Hook F M W Q₁ R₁ σ₁} {h₂ : Hook F M W Q₂ R₂ σ₂} {K : (x : Q₁) → τ → Prog Q₂ R₂ (R₁ x × τ)}
  {abs : σ₂ → σ₁ × τ}

set_option maxHeartbeats 4000000 in
theorem Follows.takeBody (S : Follows h₁ h₂ K abs) (z : RState F M) (A : Mat) (c : Corruption) (piece : Party → ModPair)
    (i : ℕ) (r : Run F M) (b : Body F) (s : σ₂) :
    (z.takeBody h₁ A c piece i r b (abs s).1).serve K (abs s).2 = up2 abs <$> z.takeBody h₂ A c piece i r b s := by
  unfold RState.takeBody
  repeat' (first
    | rfl
    | simp only [serve_seq, serve_pure, serve_map, serve_ite, S.seedsZ, S.run, S.settle, bind_map_left, map_bind,
        bind_assoc, pure_bind, map_pure, up, up2, map_ite']
    | (split <;> try simp only [*])
    | refine bind_congr' _ fun _ => ?_)


set_option maxHeartbeats 4000000 in
theorem Follows.step_start (S : Follows h₁ h₂ K abs) (A : Mat) (c : Corruption) (piece : Party → ModPair) (plan)
    (z : RState F M) (s : σ₂) :
    (engine h₁ A c piece (.inr (.start plan)) (z, (abs s).1)).serve K (abs s).2 =
      up2 abs <$> engine h₂ A c piece (.inr (.start plan)) (z, s) := by
  simp only [engine]
  repeat' (first
    | rfl
    | simp only [serve_seq, serve_pure, serve_map, serve_ite, serve_sample, S.seedsZ, S.run, S.ora, S.takeBody,
        bind_map_left, map_bind, bind_assoc, pure_bind, map_pure, up, up2, map_ite']
    | (split <;> try simp only [*])
    | refine bind_congr' _ fun _ => ?_)

set_option maxHeartbeats 4000000 in
theorem Follows.step_join (S : Follows h₁ h₂ K abs) (A : Mat) (c : Corruption) (piece : Party → ModPair) (plan) (n₁)
    (z : RState F M) (s : σ₂) :
    (engine h₁ A c piece (.inr (.join plan n₁)) (z, (abs s).1)).serve K (abs s).2 =
      up2 abs <$> engine h₂ A c piece (.inr (.join plan n₁)) (z, s) := by
  simp only [engine]
  repeat' (first
    | rfl
    | simp only [serve_seq, serve_pure, serve_map, serve_ite, serve_sample, S.seedsZ, S.run, S.ora, S.takeBody,
        bind_map_left, map_bind, bind_assoc, pure_bind, map_pure, up, up2, map_ite']
    | (split <;> try simp only [*])
    | refine bind_congr' _ fun _ => ?_)

set_option maxHeartbeats 4000000 in
theorem Follows.step_adopt (S : Follows h₁ h₂ K abs) (A : Mat) (c : Corruption) (piece : Party → ModPair) (i) (n₂)
    (z : RState F M) (s : σ₂) :
    (engine h₁ A c piece (.inr (.adopt i n₂)) (z, (abs s).1)).serve K (abs s).2 =
      up2 abs <$> engine h₂ A c piece (.inr (.adopt i n₂)) (z, s) := by
  simp only [engine]
  repeat' (first
    | rfl
    | simp only [serve_seq, serve_pure, serve_map, serve_ite, serve_sample, S.seedsZ, S.run, S.ora, S.takeBody,
        bind_map_left, map_bind, bind_assoc, pure_bind, map_pure, up, up2, map_ite']
    | (split <;> try simp only [*])
    | refine bind_congr' _ fun _ => ?_)

set_option maxHeartbeats 4000000 in
theorem Follows.step_deal (S : Follows h₁ h₂ K abs) (A : Mat) (c : Corruption) (piece : Party → ModPair) (rq) (t₁) (t₂)
    (z : RState F M) (s : σ₂) :
    (engine h₁ A c piece (.inr (.deal rq t₁ t₂)) (z, (abs s).1)).serve K (abs s).2 =
      up2 abs <$> engine h₂ A c piece (.inr (.deal rq t₁ t₂)) (z, s) := by
  simp only [engine]
  repeat' (first
    | rfl
    | simp only [serve_seq, serve_pure, serve_map, serve_ite, serve_sample, S.seedsZ, S.run, S.ora, S.takeBody,
        bind_map_left, map_bind, bind_assoc, pure_bind, map_pure, up, up2, map_ite']
    | (split <;> try simp only [*])
    | refine bind_congr' _ fun _ => ?_)

set_option maxHeartbeats 4000000 in
theorem Follows.step_part (S : Follows h₁ h₂ K abs) (A : Mat) (c : Corruption) (piece : Party → ModPair) (i) (x) (mac)
    (z : RState F M) (s : σ₂) :
    (engine h₁ A c piece (.inr (.part i x mac)) (z, (abs s).1)).serve K (abs s).2 =
      up2 abs <$> engine h₂ A c piece (.inr (.part i x mac)) (z, s) := by
  cases x <;> simp only [engine] <;>
  repeat' (first
    | rfl
    | simp only [serve_seq, serve_pure, serve_map, serve_ite, serve_sample, S.seedsZ, S.run, S.ora, S.takeBody,
        bind_map_left, map_bind, bind_assoc, pure_bind, map_pure, up, up2, map_ite']
    | (split <;> try simp only [*])
    | refine bind_congr' _ fun _ => ?_)

set_option maxHeartbeats 4000000 in
theorem Follows.step_body (S : Follows h₁ h₂ K abs) (A : Mat) (c : Corruption) (piece : Party → ModPair) (i) (b)
    (z : RState F M) (s : σ₂) :
    (engine h₁ A c piece (.inr (.body i b)) (z, (abs s).1)).serve K (abs s).2 =
      up2 abs <$> engine h₂ A c piece (.inr (.body i b)) (z, s) := by
  simp only [engine]
  repeat' (first
    | rfl
    | simp only [serve_seq, serve_pure, serve_map, serve_ite, serve_sample, S.seedsZ, S.run, S.ora, S.takeBody,
        bind_map_left, map_bind, bind_assoc, pure_bind, map_pure, up, up2, map_ite']
    | (split <;> try simp only [*])
    | refine bind_congr' _ fun _ => ?_)

set_option maxHeartbeats 4000000 in
theorem Follows.step_relay (S : Follows h₁ h₂ K abs) (A : Mat) (c : Corruption) (piece : Party → ModPair) (i)
    (z : RState F M) (s : σ₂) :
    (engine h₁ A c piece (.inr (.relay i)) (z, (abs s).1)).serve K (abs s).2 =
      up2 abs <$> engine h₂ A c piece (.inr (.relay i)) (z, s) := by
  simp only [engine]
  repeat' (first
    | rfl
    | simp only [serve_seq, serve_pure, serve_map, serve_ite, serve_sample, S.seedsZ, S.run, S.ora, S.takeBody,
        bind_map_left, map_bind, bind_assoc, pure_bind, map_pure, up, up2, map_ite']
    | (split <;> try simp only [*])
    | refine bind_congr' _ fun _ => ?_)

set_option maxHeartbeats 4000000 in
theorem Follows.step_spoil (S : Follows h₁ h₂ K abs) (A : Mat) (c : Corruption) (piece : Party → ModPair) (i)
    (z : RState F M) (s : σ₂) :
    (engine h₁ A c piece (.inr (.spoil i)) (z, (abs s).1)).serve K (abs s).2 =
      up2 abs <$> engine h₂ A c piece (.inr (.spoil i)) (z, s) := by
  simp only [engine]
  repeat' (first
    | rfl
    | simp only [serve_seq, serve_pure, serve_map, serve_ite, serve_sample, S.seedsZ, S.run, S.ora, S.takeBody,
        bind_map_left, map_bind, bind_assoc, pure_bind, map_pure, up, up2, map_ite']
    | (split <;> try simp only [*])
    | refine bind_congr' _ fun _ => ?_)

set_option maxHeartbeats 4000000 in
theorem Follows.step_view (S : Follows h₁ h₂ K abs) (A : Mat) (c : Corruption) (piece : Party → ModPair) (i)
    (z : RState F M) (s : σ₂) :
    (engine h₁ A c piece (.inr (.view i)) (z, (abs s).1)).serve K (abs s).2 =
      up2 abs <$> engine h₂ A c piece (.inr (.view i)) (z, s) := by
  simp only [engine]
  repeat' (first
    | rfl
    | simp only [serve_seq, serve_pure, serve_map, serve_ite, serve_sample, S.seedsZ, S.run, S.ora, S.takeBody,
        bind_map_left, map_bind, bind_assoc, pure_bind, map_pure, up, up2, map_ite']
    | (split <;> try simp only [*])
    | refine bind_congr' _ fun _ => ?_)

set_option maxHeartbeats 4000000 in
theorem Follows.step_onlineKey (S : Follows h₁ h₂ K abs) (A : Mat) (c : Corruption) (piece : Party → ModPair) (i)
    (z : RState F M) (s : σ₂) :
    (engine h₁ A c piece (.inr (.onlineKey i)) (z, (abs s).1)).serve K (abs s).2 =
      up2 abs <$> engine h₂ A c piece (.inr (.onlineKey i)) (z, s) := by
  simp only [engine]
  repeat' (first
    | rfl
    | simp only [serve_seq, serve_pure, serve_map, serve_ite, serve_sample, S.seedsZ, S.run, S.ora, S.takeBody,
        bind_map_left, map_bind, bind_assoc, pure_bind, map_pure, up, up2, map_ite']
    | (split <;> try simp only [*])
    | refine bind_congr' _ fun _ => ?_)

set_option maxHeartbeats 4000000 in
/-- **The engine follows.** Each ask of the engine over the first hook, with its calls answered by `K`, does what the
same ask does over the second hook, read through `abs`. -/
theorem Follows.step (S : Follows h₁ h₂ K abs) (A : Mat) (c : Corruption) (piece : Party → ModPair)
    (q : (W.Q ⊕ Call F M) ⊕ RAsk F M) (z : RState F M) (s : σ₂) :
    (engine h₁ A c piece q (z, (abs s).1)).serve K (abs s).2 = up2 abs <$> engine h₂ A c piece q (z, s) := by
  rcases q with y | q
  · simp only [engine, serve_seq, serve_pure, S.ora, bind_map_left, map_bind, bind_assoc, pure_bind, map_pure, up, up2,
      S.hiddenKeys]
    refine bind_congr' _ fun a => ?_
    rcases y with y | y
    · rfl
    · cases y <;> rfl
  cases q
  case sign x =>
    cases x <;> simp only [engine, serve_map, serve_pure, S.sign, Functor.map_map, map_pure, up, up2]
  all_goals first
    | apply S.step_start | apply S.step_join | apply S.step_adopt | apply S.step_deal | apply S.step_part
    | apply S.step_body | apply S.step_relay | apply S.step_spoil | apply S.step_view | apply S.step_onlineKey

/-- **A whole run follows.** A program served by the engine over the first hook, with the calls of that run answered by
`K`, gives what it gives when served by the engine over the second hook, read through `abs`. -/
theorem Follows.serve (S : Follows h₁ h₂ K abs) (A : Mat) (c : Corruption) (piece : Party → ModPair) {α : Type}
    (p : Prog ((W.Q ⊕ Call F M) ⊕ RAsk F M) (Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M)) α) (z : RState F M) (s : σ₂) :
    (p.serve (engine h₁ A c piece) (z, (abs s).1)).serve K (abs s).2 =
      up2 abs <$> p.serve (engine h₂ A c piece) (z, s) := by
  rw [serve_serve_pair]
  have e := serve_abs (h := engine h₂ A c piece)
    (h' := fun x (u : (RState F M × σ₁) × τ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (engine h₁ A c piece x u.1).serve K u.2)
    (fun u => ((u.1, (abs u.2).1), (abs u.2).2))
    (fun x u => by simp only [S.step, up2, Functor.map_map]) p (z, s)
  simp only at e
  rw [← e, Functor.map_map]
  rfl
end
end Nunatak.Engine
