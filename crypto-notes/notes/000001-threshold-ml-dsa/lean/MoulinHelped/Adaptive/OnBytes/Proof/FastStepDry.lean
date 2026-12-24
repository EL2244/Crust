import MoulinHelped.Adaptive.OnBytes.Proof.LinkStepIdeal
import MoulinHelped.Adaptive.Proof.MoreCalm
import Common.Hops.Proof.Eval
/-! # A step of four rounds reads its pad only where it sends

On fixed oracles the steps make no draw. So whether a step sends does not depend on its pad, and the game over ideal
channels draws the table of a new transcript exactly where the step sends. -/
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Step
open Classical Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

/-- A list of tables by transcript. -/
abbrev Lst (G : Setup) := List (Transcript G × Table G)
section
variable [Bad] (g : (z : Ora) → z.Ans) (c : ℕ)
/-- The rounds of the game over ideal channels. -/
abbrev ρI : Rounds G X := ⟨fun _ => sample (unif _), fun π a f x s => pure (s.roundOn π a f x)⟩
/-- The run sends. -/
def Sent {σ : Type} (r : Response G × σ) : Prop := r.1 matches .sent _
/-- The steps with the bare hook. -/
abbrev bS (x : Vals) (p : PostCommit G Unit) (s : State G) : X (Response G × State G) := State.fastSettle bared c x p s
/-- The same steps under the rounds of the game over ideal channels. -/
abbrev iS (x : Vals) (p : PostCommit G Unit) (s : State G) (L : Lst G) : X ((Response G × State G) × Lst G) :=
  State.fastSettle (ρI.hooks realHooks) c x p s L
theorem noDraw_bS (x : Vals) : ∀ (p : PostCommit G Unit) (s : State G), NoDraw (bS c x p s)
  | .ask z k, s => by
    simp only [bS, State.fastSettle]
    cases s.runs[c]? with
    | none => trivial
    | some a => exact noDraw_bind (More.noDraw_serve s a z) fun r => noDraw_bS x (k r.1) r.2
  | .send f k, s => by
    simp only [bS, State.fastSettle]
    cases s.runs[c]? with
    | none => trivial
    | some a => exact noDraw_map _ trivial
  | .done _, _ | .fail, _ => trivial
theorem serve_runs' (s : State G) (a : OnlineRun G) (z : Ask) : (eval g (s.serve a z)).2.runs = s.runs := by
  cases z <;> simp only [MoulinHelped.Adaptive.State.serve, eval_map, eval_bind, eval_pure]
theorem sent_iff (x : Vals) : ∀ (p : PostCommit G Unit) (s : State G), Sent (eval g (bS c x p s)) ↔ Sent (eval g (bS c 0 p s))
  | .ask z k, s => by
    simp only [bS, State.fastSettle]
    cases s.runs[c]? with
    | none => exact Iff.rfl
    | some a => simp only [Option.elim, eval_bind]; exact sent_iff x _ _
  | .send f k, s => by
    simp only [bS, State.fastSettle]
    cases s.runs[c]? with
    | none => exact Iff.rfl
    | some a => simp [Sent, bared, State.bare]
  | .done _, _ | .fail, _ => Iff.rfl
theorem quiet_eq (x : Vals) : ∀ (p : PostCommit G Unit) (s : State G), ¬ Sent (eval g (bS c 0 p s)) → eval g (bS c x p s) = eval g (bS c 0 p s)
  | .ask z k, s, h => by
    cases e : s.runs[c]? with
    | none => simp only [bS, State.fastSettle, e, Option.elim]
    | some a =>
      simp only [bS, State.fastSettle, e, Option.elim, eval_bind] at h ⊢
      exact quiet_eq x _ _ h
  | .send f k, s, h => by
    cases e : s.runs[c]? with
    | none => simp only [bS, State.fastSettle, e, Option.elim]
    | some a => simp [bS, State.fastSettle, e, Sent, bared, State.bare] at h
  | .done _, _, _ | .fail, _, _ => rfl
/-- The pad of run a on the table π. -/
def padOn (π : Table G) (a : OnlineRun G) : Vals := padAmong π (a.transcript.task.signers \ G.corrupt) a.party
theorem split (x : Vals) (a : OnlineRun G) (L : Lst G) : ∀ (p : PostCommit G Unit) (s : State G), s.runs[c]? = some a →
    fixed g (iS c x p s L) = if Sent (eval g (bS c 0 p s)) then
      match L.lookup a.transcript with
      | some π => .pure (eval g (bS c (padOn π a + x) p s), L)
      | none => (unif (Table G)).map fun π => (eval g (bS c (padOn π a + x) p s), L ++ [(a.transcript, π)])
    else .pure (eval g (bS c x p s), L)
  | .ask z k, s, h => by
    have eB (x' : Vals) : eval g (bS c x' (.ask z k) s) = eval g (bS c x' (k (eval g (s.serve a z)).1) (eval g (s.serve a z)).2) := by
      simp only [bS, State.fastSettle, h, Option.elim, eval_bind]; rfl
    have eI : fixed g (iS c x (.ask z k) s L) = fixed g (iS c x (k (eval g (s.serve a z)).1) (eval g (s.serve a z)).2 L) := by
      simp only [iS, State.fastSettle, h, Option.elim, Rounds.hooks, bind, StateT.bind, realHooks, id]
      rw [show ∀ {α β : Type} (p : X α) (f : α → X β), Prog.bind p f = p >>= f from fun _ _ => rfl, fixed_bind, fixed_map,
        fixed_eval g (More.noDraw_serve s a z), PMF.pure_map, PMF.pure_bind]
    rw [eI]; simp only [eB]
    exact split x a L _ _ (by rw [serve_runs']; exact h)
  | .send f k, s, h => by
    have sent : Sent (eval g (bS c 0 (.send f k) s)) := by simp [bS, State.fastSettle, h, Sent, bared, State.bare]
    rw [if_pos sent]
    by_cases hf : f.holds (s.last a) <;>
    rcases e : L.lookup a.transcript with _ | π <;>
    simp [iS, bS, State.fastSettle, h, Rounds.hooks, e, bared, State.bare, State.roundOn, padOn, add_assoc, hf, Functor.map, StateT.map,
      StateT.bind, bind, fixed_bind, fixed_map, fixed_pure, sample] <;>
    first | rfl | (simp only [PMF.map]; rfl)
  | .done _, s, h => by simp [iS, bS, State.fastSettle, Sent, eval_pure]; rfl
  | .fail, s, h => by simp [iS, bS, State.fastSettle, Sent, eval_pure]; rfl
theorem settle_le (x : Vals) (a : OnlineRun G) (L : Lst G) (p : PostCommit G Unit) (s : State G) (h : s.runs[c]? = some a) {α : Type}
    (Φ : α → Response G × State G → ENNReal) (Φ' : (Response G × State G) × Lst G → ENNReal) (t₀ : α) (t₁ : Table G → α)
    (keep : ∀ r, (Sent r → ∃ π, L.lookup a.transcript = some π) → Φ t₀ r ≤ Φ' (r, L)) (grow : ∀ π r, Sent r → L.lookup a.transcript = none → Φ (t₁ π) r ≤ Φ' (r, L ++ [(a.transcript, π)])) :
    (if Sent (eval g (bS c 0 p s)) then
      match L.lookup a.transcript with
      | some π => Φ t₀ (eval g (bS c (padOn π a + x) p s))
      | none => avg (unif (Table G)) fun π => Φ (t₁ π) (eval g (bS c (padOn π a + x) p s))
    else Φ t₀ (eval g (bS c x p s))) ≤ avg (fixed g (iS c x p s L)) Φ' := by
  rw [split g c x a L p s h]
  split_ifs with hs
  · rcases e : L.lookup a.transcript with _ | π
    · rw [avg_map]; exact avg_le_avg fun π _ => grow π _ ((sent_iff g c _ p s).2 hs) e
    · simp only [avg_pure]; exact keep _ fun _ => ⟨π, e⟩
  · simp only [avg_pure]; exact keep _ fun q => (hs ((sent_iff g c x p s).1 q)).elim
end
section
variable [Bad] {m : Type → Type 1} [Monad m]
/-- What the opening of a session of four rounds does before its first step: the run, the new state and the steps. -/
def openPre (c : ℕ) (ts : List ℕ) (msg : Bytes) (s : State G) : Option (ℕ × State G × PostCommit G Unit × List (Party G × Task G × ℕ)) :=
  match s.runs[c]? with
  | none => none
  | some a => match a.result with
    | some (some pool) => if ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, pool.image τ ≠ none) ∧ a.party ∈ a.transcript.task.signers then
        let left : ReadyBatch := { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }
        some (s.runs.length, { s with runs := s.runs.set c { a with result := some (some left) } ++
          [⟨a.party, ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩, a.own, [], none, none⟩] },
          fastSigning a.transcript.task a.party pool ts msg, [(a.party, a.transcript.task, ts.length)])
      else none
    | _ => none
theorem open_eq (η : Hooks G m) (c : ℕ) (ts : List ℕ) (msg : Bytes) (x : Vals) (s : State G) : State.openFour η c ts msg x s =
    (openPre c ts msg s).elim (pure ((.quiet, []), s)) fun q => (fun y => ((y.1, q.2.2.2), y.2)) <$> State.fastSettle η q.1 x q.2.2.1 q.2.1 := by
  unfold State.openFour openPre
  rcases h1 : s.runs[c]? with _ | a
  · rfl
  simp only
  rcases h2 : a.result with _ | _ | pool
  · rfl
  · rfl
  simp only
  split_ifs <;> rfl
/-- What a reply in a session of four rounds does before its step. -/
def nextPre (c : ℕ) (r : Broadcast G) (s : State G) : Option (State G × PostCommit G Unit) :=
  match s.runs[c]?, s.fast.waits.lookup c with
  | some a, some k =>
    let s' : State G := { s with runs := s.runs.set c { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } }
    some ({ s' with fast := { s'.fast with waits := s.fast.waits.filter (·.1 ≠ c) } }, k r 0)
  | _, _ => none
theorem next_eq (η : Hooks G m) (c : ℕ) (r : Broadcast G) (x : Vals) (s : State G) : State.answer η (.fastNext c r x) s =
    (nextPre c r s).elim (pure (.quiet, s)) fun q => State.fastSettle η c x q.2 q.1 := by
  unfold State.answer nextPre
  rcases h1 : s.runs[c]? with _ | a <;> rcases h2 : s.fast.waits.lookup c with _ | k <;> simp only [h1, h2] <;> rfl
end
end MoulinHelped.Adaptive.OnBytes.Linking.Step
