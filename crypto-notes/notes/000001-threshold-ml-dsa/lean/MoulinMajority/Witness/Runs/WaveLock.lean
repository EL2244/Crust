import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.Blame.LateBase
import MoulinMajority.Witness.Runs.LateStep
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (no : Party G → ℕ)
  (D₀ : Transcript G) (q₀ : Party G → PostCommit G (Option ReadyBatch))

def servedW {β : Type} : PostCommit G β → List Ask × PostCommit G β
  | .ask x k => let y := servedW (k (x.at g)); (x :: y.1, y.2)
  | p => ([], p)

def lateAtW : ℕ → Party G → List Ask × PostCommit G (Option ReadyBatch)
  | 0, j => servedW g (q₀ j)
  | n + 1, j => match (lateAtW n j).2 with
    | .send _ k => servedW g (k (lateView t S own fun i => (lateAtW n i).2).broadcast (lateGot t S own (fun i => (lateAtW n i).2) j))
    | p => ([], p)
def lqW (n : ℕ) : Party G → PostCommit G (Option ReadyBatch) := fun i => (lateAtW g t S own q₀ n i).2
def DlW : ℕ → Transcript G
  | 0 => D₀
  | n + 1 => ⟨D₀.task, (lateView t S own (lqW g t S own q₀ n)).broadcast :: (DlW n).past⟩
def lrunW : ℕ → Party G → OnlineRun G
  | 0, j => settleRun ⟨j, D₀, (no j, own j), [], none, none⟩ (lqW g t S own q₀ 0 j)
  | n + 1, j => settleRun { lrunW n j with wait := none, transcript := DlW g t S own D₀ q₀ (n + 1) } (lqW g t S own q₀ (n + 1) j)

def loggedW (s : State G) (a : OnlineRun G) : List Ask → State G
  | [] => s
  | x :: l => loggedW (s.served a x (x.at g)) a l

theorem served_runs (s : State G) (a : OnlineRun G) (x : Ask) (y : x.Ans) : (s.served a x y).runs = s.runs ∧
    (s.served a x y).tags = s.tags := by
  cases x <;> exact ⟨rfl, rfl⟩

theorem loggedW_runs (s : State G) (a : OnlineRun G) : ∀ l, (loggedW g s a l).runs = s.runs ∧ (loggedW g s a l).tags = s.tags
  | [] => ⟨rfl, rfl⟩
  | x :: l => by
    obtain ⟨h1, h2⟩ := loggedW_runs (s.served a x (x.at g)) a l
    exact ⟨h1.trans (served_runs s a x _).1, h2.trans (served_runs s a x _).2⟩

theorem fixed_serve (s : State G) (a : OnlineRun G) (x : Ask) :
    fixed g (s.serve a x) = PMF.pure (x.at g, s.served a x (x.at g)) := by
  rw [Hop.fixed_eval g (noDraw_serve' a x), eval_serve]

theorem settle_servedW (c : ℕ) (a : OnlineRun G) : ∀ (p : PostCommit G (Option ReadyBatch)) (s : State G), s.runs[c]? = some a →
    fixed g (State.settle realHooks c p s) = fixed g (State.settle realHooks c (servedW g p).2 (loggedW g s a (servedW g p).1)) := by
  intro p
  induction p with
  | ask x k ih =>
    intro s hc
    rw [late_ask g s c a hc x k, fixed_serve, PMF.pure_bind]
    exact ih _ _ (by rw [(served_runs s a x _).1]; exact hc)
  | done b => intro s _; rfl
  | fail => intro s _; rfl
  | send f k => intro s _; rfl

theorem late_oneW (s : State G) (c : ℕ) (a : OnlineRun G) (hc : s.runs[c]? = some a) (r : Broadcast G) (p : Private G)
    {q : PostCommit G (Option ReadyBatch)} (hq : a.take s.tags (fun _ => False) r p = some (.inr q)) :
    fixed g (State.answer realHooks (.next c r p) s) = fixed g (State.settle realHooks c (servedW g q).2
      (loggedW g { s with runs := s.runs.set c (lateHeard a r) } (lateHeard a r) (servedW g q).1)) := by
  rw [late_next g s c r p a hc hq]
  have hlt : c < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc with ⟨h, -⟩; exact h
  exact settle_servedW g c (lateHeard a r) q _ (by simp [List.getElem?_set_self hlt]; rfl)
end MoulinMajority.Witness
