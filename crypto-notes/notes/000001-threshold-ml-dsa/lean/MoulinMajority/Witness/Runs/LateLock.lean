import MoulinMajority.Witness.Runs.Late
open Common.Hop
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (no : Party G → ℕ)
  (D₀ : Transcript G) (q₀ : Party G → PostCommit G (Option ReadyBatch))

def servedLog {β : Type} : PostCommit G β → List Ask × PostCommit G β
  | .ask (.matrix rho) k => let y := servedLog (k (g (Ora.a rho))); (.matrix rho :: y.1, y.2)
  | .ask (.weights rid ω) k => let y := servedLog (k (g (Ora.tie rid ω))); (.weights rid ω :: y.1, y.2)
  | .ask (.store key sh) k => let y := servedLog (k ()); (.store key sh :: y.1, y.2)
  | .ask (.report key) k => let y := servedLog (k ()); (.report key :: y.1, y.2)
  | p => ([], p)

def lateSpread (q : Party G → PostCommit G (Option ReadyBatch)) : Prop := ∃ j ∈ S, ∃ m k, q j = .send m k ∧ m.spread
def lateView (q : Party G → PostCommit G (Option ReadyBatch)) : View G :=
  honest t (decide (lateSpread S q)) (fun j => match q j with | .send m _ => m.body (own j) | _ => {}) {}
def lateGot (q : Party G → PostCommit G (Option ReadyBatch)) (j : Party G) : Party G → Vals :=
  if lateSpread S q then ((lateView t S own q).priv j).received false else (lateView t S own q).broadcast.list
def lateAt : ℕ → Party G → List Ask × PostCommit G (Option ReadyBatch)
  | 0, j => servedLog g (q₀ j)
  | n + 1, j => match (lateAt n j).2 with
    | .send _ k => servedLog g (k (lateView t S own fun i => (lateAt n i).2).broadcast (lateGot t S own (fun i => (lateAt n i).2) j))
    | p => ([], p)
def lq (n : ℕ) : Party G → PostCommit G (Option ReadyBatch) := fun i => (lateAt g t S own q₀ n i).2
def Dl : ℕ → Transcript G
  | 0 => D₀
  | n + 1 => ⟨D₀.task, (lateView t S own (lq g t S own q₀ n)).broadcast :: (Dl n).past⟩
def settleRun (a : OnlineRun G) : PostCommit G (Option ReadyBatch) → OnlineRun G
  | .send f k => { a with wait := some k, log := (f, f.body a.own.2) :: a.log }
  | .done b => { a with result := do let x ← b; pure (some x) }
  | _ => a
def lrun : ℕ → Party G → OnlineRun G
  | 0, j => settleRun ⟨j, D₀, (no j, own j), [], none, none⟩ (lq g t S own q₀ 0 j)
  | n + 1, j => settleRun { lrun n j with wait := none, transcript := Dl g t S own D₀ q₀ (n + 1) } (lq g t S own q₀ (n + 1) j)

def afterAsk (s : State G) (a : OnlineRun G) : Ask → State G
  | .store key sh => { s with stored := (a.party, key, sh a.own.2) :: s.stored }
  | .report key => { s with reports := (a.party, key) :: s.reports }
  | _ => s
def logged (s : State G) (a : OnlineRun G) : List Ask → State G
  | [] => s
  | x :: l => logged (afterAsk s a x) a l

theorem logged_runs (s : State G) (a : OnlineRun G) : ∀ l, (logged s a l).runs = s.runs ∧ (logged s a l).tags = s.tags
  | [] => ⟨rfl, rfl⟩
  | x :: l => by
    have := logged_runs (afterAsk s a x) a l
    cases x <;> exact this

theorem settle_served (c : ℕ) (a : OnlineRun G) : ∀ (p : PostCommit G (Option ReadyBatch)) (s : State G), s.runs[c]? = some a →
    fixed g (State.settle realHooks c p s) = fixed g (State.settle realHooks c (servedLog g p).2 (logged s a (servedLog g p).1)) := by
  intro p
  induction p with
  | ask x k ih =>
    intro s hc
    cases x with
    | matrix rho =>
      rw [late_ask g s c a hc]
      simp only [State.serve, fixed_map]
      rw [fixed_call]; simp only [PMF.pure_map, PMF.pure_bind]
      exact ih _ s hc
    | weights rid ω =>
      rw [late_ask g s c a hc]
      simp only [State.serve, fixed_map]
      rw [fixed_call]; simp only [PMF.pure_map, PMF.pure_bind]
      exact ih _ s hc
    | store key sh =>
      rw [late_ask g s c a hc]
      simp only [State.serve, fixed_pure, PMF.pure_bind]
      exact ih () _ (by simpa using hc)
    | report key =>
      rw [late_ask g s c a hc]
      simp only [State.serve, fixed_pure, PMF.pure_bind]
      exact ih () _ (by simpa using hc)
    | spend key A m => rfl
    | offsets r A mu wt => rfl
  | done b => intro s _; rfl
  | fail => intro s _; rfl
  | send f k => intro s _; rfl
end MoulinMajority.Witness
