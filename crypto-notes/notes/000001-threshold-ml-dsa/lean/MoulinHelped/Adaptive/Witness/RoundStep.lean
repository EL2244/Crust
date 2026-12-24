import MoulinHelped.Adaptive.Static.Proof.Fast.TidyPieces
import MoulinHelped.Adaptive.Witness.Falls
import MoulinHelped.Adaptive.Witness.Rounds
import MoulinHelped.Adaptive.Witness.Same
import Moulin.Proof.Chain.WitPath
/-! # One step of a four-round session in the game with falls -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common.Hop hiding Tables
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Correct (Tables)
open Shared.Gauss (Chal)
variable {G : Setup} {g : Tables}

/-- The state after run c, which is a, has formed y in the step f. -/
def spoke (s : State G) (c : ℕ) (a : OnlineRun G) (f : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G Unit) (y : Vals) :
    State G := { s with
  runs := s.runs.set c { a with log := (f, { sum := f.shown y }) :: a.log }
  fast := { s.fast with marks := ((a.party, a.transcript), y) :: s.fast.marks, waits := (c, k) :: s.fast.waits } }
/-- The list of streams once the transcript d has the streams π. -/
def linked (l : List (Transcript G × Table G)) (d : Transcript G) (π : Table G) := if l.lookup d = none then l ++ [(d, π)] else l
theorem lookup_linked {l : List (Transcript G × Table G)} {d π} (h : l.lookup d = none ∨ l.lookup d = some π) (d') :
    (linked l d π).lookup d' = if d' = d then some π else l.lookup d' := by
  unfold linked
  rcases h with h | h
  · rw [if_pos h, List.lookup_append]
    split_ifs with e
    · rw [e, h]; simp
    · simp [List.lookup_cons, beq_false_of_ne e]
  · rw [if_neg (by simp [h])]
    split_ifs with e
    · rw [e, h]
    · rfl
theorem send_mem [Bad] {s : State G} {c a} (hc : s.runs[c]? = some a) (f k x) {l π} (h : l.lookup a.transcript = none ∨ l.lookup a.transcript = some π)
    (hf : f.holds (s.last a)) {y} (hy : y = term a.transcript.task a.party f a.own.2 + padAmong π (a.transcript.task.signers \ G.corrupt) a.party + x) :
    ((.sent { sum := f.shown y }, spoke s c a f k y), linked l a.transcript π) ∈
      (fixed g (State.fastSettle (rounds.hooks realHooks) c x (.send f k) s l)).support := by
  subst hy
  simp only [State.fastSettle, hc, Option.elim_some]
  show _ ∈ (fixed g ((Option.elim (l.lookup a.transcript) _ _ >>= _) >>= _)).support
  unfold linked
  rcases h with h | h
  · rw [h, if_pos rfl, Option.elim_none, bind_map_left, LawfulMonad.bind_assoc, Up.fixed_bind]
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨π, ?_, ?_⟩
    · rw [show fixed g (sample (unif (Table G)) : X (Table G)) = unif (Table G) from PMF.bind_pure _]
      exact PMF.mem_support_uniformOfFintype _
    · simp only [if_pos hf]; exact (PMF.mem_support_pure_iff _ _).2 rfl
  · rw [h, if_neg nofun, Option.elim_some, pure_bind]
    simp only [if_pos hf]; exact (PMF.mem_support_pure_iff _ _).2 rfl
theorem settle_ask [Bad] {s s' : State G} {c a} (hc : s.runs[c]? = some a) {q k y} (x l) (h : fixed g (s.serve a q) = .pure (y, s')) :
    fixed g (State.fastSettle (rounds.hooks realHooks) c x (.ask q k) s l) = fixed g (State.fastSettle (rounds.hooks realHooks) c x (k y) s' l) := by
  simp only [State.fastSettle, hc, Option.elim_some]
  show fixed g (((·, l) <$> State.serve s a q) >>= _) = _
  rw [bind_map_left, Up.fixed_bind, h, PMF.pure_bind]
theorem still_digest (k : PK) (m : Bytes) : NoDraw (digest hash k m) := by
  unfold digest
  exact noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_pure _
/-- The message representative at the table g. -/
def muAt (g : Tables) (p : ReadyBatch) (m : Bytes) : Bytes := eval g (digest hash (p.key.pk p.A) m)
theorem serve_spend (s : State G) (a : OnlineRun G) (p : ReadyBatch) (m : Bytes) : fixed g (s.serve a (.spend p.key p.A m)) =
    .pure (muAt g p m, { s with sessions := (p.key.keyNo, a.transcript, m, muAt g p m) :: s.sessions }) := by
  simp only [State.serve, fixed_map, fixed_eval g (still_digest _ _), PMF.pure_map, muAt]
/-- The picks at the table g. -/
def picksAt (g : Tables) (r : Row) (A : Mat) (mu : Bytes) (wt : ℕ → Option Digits) : ℕ → Option Pick := fun τ =>
  if h : τ < 32 then eval g (each 32 fun τ => (wt τ).elim (pure none) (pickOffset r hash A mu)) ⟨τ, h⟩ else none
attribute [local irreducible] pickOffset least in
theorem serve_offsets (s : State G) (a : OnlineRun G) (r A mu wt) : fixed g (s.serve a (.offsets r A mu wt)) = .pure (picksAt g r A mu wt, s) := by
  have nd : NoDraw (each 32 fun τ : Fin 32 => (wt τ).elim (pure none) (pickOffset r hash A mu)) :=
    noDraw_each fun τ => by
      cases wt τ with
      | none => exact noDraw_pure _
      | some w => exact Chain.noDraw_steer r A mu w
  simp only [State.serve]
  rw [fixed_map, fixed_eval g nd, PMF.pure_map]
  rfl

variable (g) (b : Session G)
/-- The challenges that the first reply gives. -/
def Session.ch (τ : ℕ) : Option Chal := (picksAt g b.batch.task.row b.pool.A (muAt g b.pool b.msg) (tildes b.pool [b.τ] b.r₁.sum) τ).map (·.c)
/-- The step of signer i in round k. -/
def Session.out (k : ℕ) (i : Party G) : Outgoing G OutputShares := match k with
  | 0 => sentW b.pool.A [b.τ] (b.pool.on [b.τ])
  | 1 => sentGv b.batch.task b.pool.maskedKey (b.ch g) [b.τ] [b.τ] b.r₁.sum
  | 2 => sentAcc b.batch.task i (b.ch g) [b.τ] b.r₂.sum
  | _ => sentShut b.batch.task i (b.ch g) [b.τ] b.r₂.sum b.r₃.sum
/-- What follows this step. -/
def Session.next (k : ℕ) (i : Party G) : Broadcast G → (Party G → Vals) → PostCommit G Unit := match k with
  | 0 => fun r _ => shortGv b.batch.task i b.pool [b.τ] (muAt g b.pool b.msg) r.sum
  | 1 => fun r _ => shortAcc b.batch.task i (b.ch g) [b.τ] r.sum
  | 2 => fun r _ => shortShut b.batch.task i (b.ch g) [b.τ] b.r₂.sum r.sum
  | _ => fun _ _ => .fail
variable {g b}
theorem next_zero (h : b.ch g b.τ ≠ none) (i) : ∃ k, b.next g 0 i b.r₁ 0 = .ask (.offsets b.batch.task.row b.pool.A (muAt g b.pool b.msg) (tildes b.pool [b.τ] b.r₁.sum)) k ∧
    k (picksAt g b.batch.task.row b.pool.A (muAt g b.pool b.msg) (tildes b.pool [b.τ] b.r₁.sum)) = .send (b.out g 1 i) (b.next g 1 i) := by
  refine ⟨_, rfl, ?_⟩
  have l : ([b.τ].filter fun τ => (picksAt g b.batch.task.row b.pool.A (muAt g b.pool b.msg) (tildes b.pool [b.τ] b.r₁.sum) τ).map (·.c) ≠ none) = [b.τ] :=
    List.filter_cons_of_pos (decide_eq_true h)
  dsimp only
  rw [l, if_pos (List.cons_ne_nil _ _)]; rfl
theorem says_out [Bad] (h : b.ch g b.τ ≠ none) (i) : ∀ k < 4, Says g (fastSigning b.batch.task i b.pool [b.τ] b.msg) (b.replies k) (b.out g k i) := by
  intro k hk
  let a : OnlineRun G := ⟨i, b.batch, (0, 0), [], none, none⟩
  obtain ⟨q, e₁, e₂⟩ := next_zero h i
  rw [short_eq]
  refine .ask GameState.init.2 _ a (serve_spend _ _ _ _) ?_
  have one {rs f} (u : Says g (.send (b.out g 1 i) (b.next g 1 i)) rs f) : Says g (b.next g 0 i b.r₁ 0) rs f :=
    e₁ ▸ .ask GameState.init.2 _ a (serve_offsets _ _ _ _ _ _) (e₂ ▸ u)
  interval_cases k
  exacts [.now _ _, .later (one (.now _ _)), .later (one (.later (.now _ _))), .later (one (.later (.later (.now _ _))))]
theorem round_inj {k k' : ℕ} (h : k < 4) (h' : k' < 4) (e : b.round k = b.round k') : k = k' := by
  have := congrArg (·.past.length) e
  simp only [Session.round, Session.replies, List.length_append, List.length_reverse, List.length_take, List.length_cons, List.length_nil] at this
  omega
end MoulinHelped.Adaptive.Witness
