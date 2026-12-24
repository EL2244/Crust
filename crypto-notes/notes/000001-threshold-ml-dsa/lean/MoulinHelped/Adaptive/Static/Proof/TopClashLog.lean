-- Counterpart under static corruption: `MoulinHelped.Proof.TopClashLog`.
import Common.Hops.Proof.Eval
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Signer.Whole.TopClash
import MoulinHelped.Adaptive.Static.Proof.Packed.Base
open Common.Hop MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Share (leaves_logger)
open Common.Hop (leaves_imp)
variable {G : Setup} {α β : Type}

def Logged (s : State G) (L : Seen Ora.Ans) : Prop :=
  ∀ y ∈ s.sessions, ∃ tr o, tr.length = 64 ∧ ⟨.h (tr ++ y.2.2.1), o⟩ ∈ L ∧ y.2.2.2 = take 64 o
theorem Logged.mono {s : State G} {L L'} (h : Logged s L) (l : L ⊆ L') : Logged s L' := fun y hy =>
  let ⟨tr, o, p, q, r⟩ := h y hy; ⟨tr, o, p, l q, r⟩
theorem Logged.same {s s' : State G} {L} (h : Logged s L) (e : s'.sessions = s.sessions) : Logged s' L := fun y hy => h y (e ▸ hy)
def Good (s : State G) (p : X (β × State G)) : Prop :=
  ∀ L, Logged s L → Leaves (fun r => Logged r.1.2 r.2) (p.serve (logger Up.watched) L)
theorem good_pure {s s' : State G} (b : β) (e : s'.sessions = s.sessions) : Good s (pure (b, s')) := fun _ hL => hL.same e
theorem good_bind {s : State G} {p : X (α × State G)} {f : α × State G → X (β × State G)} (hp : Good s p)
    (hf : ∀ r : α × State G, Good r.2 (f r)) : Good s (p >>= f) := fun L hL => by
  rw [Up.serve_bind]
  exact leaves_bind (hp L hL) fun r hr => hf r.1 r.2 hr
theorem good_map {s : State G} {q : X α} {f : α → β × State G} (hf : ∀ a, (f a).2.sessions = s.sessions) : Good s (f <$> q) :=
  fun L hL => by
    rw [map_eq_pure_bind, Up.serve_bind]
    exact leaves_bind (leaves_logger Up.watched (leaves_true q) L) fun r hr => (hL.same (hf r.1)).mono hr.2
theorem good_serve (s : State G) (a : OnlineRun G) (x : Ask) : Good s (s.serve a x) := by
  cases x with
  | spend key A msg =>
    intro L hL o o'
    dsimp only [Up.watched, ↓reduceIte]
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · refine ⟨take 64 o, o', length_take64 o, ?_, ?_⟩
      · exact List.mem_cons_self
      · dsimp only
    · exact hL.mono (fun _ e => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)) y hy
  | store key share => exact good_pure () rfl
  | report key => exact good_pure () rfl
  | _ => exact good_map fun _ => rfl
theorem good_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) : Good s (State.settle realHooks c p s) := by
  induction p generalizing s with
  | done b => exact good_pure _ rfl
  | fail => exact good_pure _ rfl
  | send f k =>
    unfold State.settle
    cases s.runs[c]? with
    | none => exact good_pure _ rfl
    | some a => exact good_pure _ rfl
  | ask x k ih =>
    unfold State.settle
    cases s.runs[c]? with
    | none => exact good_pure _ rfl
    | some a => exact good_bind (good_serve s a x) fun r => ih r.1 r.2
theorem Good.of_same {s s' : State G} {p : X (β × State G)} (h : Good s' p) (e : s'.sessions = s.sessions) : Good s p :=
  fun L hL => h L (hL.same e)
theorem good_bind' {s : State G} {q : X α} {f : α → X (β × State G)} (hf : ∀ a, Good s (f a)) : Good s (q >>= f) :=
  fun L hL => by
    rw [Up.serve_bind]
    exact leaves_bind (leaves_logger Up.watched (leaves_true q) L) fun r hr => hf r.1 r.2 (hL.mono hr.2)
theorem Fast.Top.good_ret {s : State G} (y : β × State G) (e : y.2.sessions = s.sessions) : Good s (pure y) := fun _ hL => hL.same e
open MoulinHelped.Adaptive.Fast.Top
theorem Fast.Top.good_map' {s : State G} {p : X (α × State G)} (hp : Good s p) (g : α × State G → β × State G)
    (hg : ∀ r, (g r).2.sessions = r.2.sessions) : Good s (g <$> p) := by
  rw [map_eq_pure_bind]
  exact good_bind hp fun r => good_ret _ (hg r)
theorem Fast.Top.good_padded (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) : Good s (State.padded a f x s) := by
  unfold State.padded
  dsimp only
  split
  · exact good_bind' fun _ => good_ret _ rfl
  · exact good_pure _ rfl
theorem Fast.Top.good_brief (c : ℕ) (x : Vals) (p : PostCommit G Unit) (s : State G) : Good s (State.fastSettle realHooks c x p s) := by
  induction p generalizing s with
  | done b => exact good_pure _ rfl
  | fail => exact good_pure _ rfl
  | send f k =>
    unfold State.fastSettle
    cases s.runs[c]? with
    | none => exact good_pure _ rfl
    | some a => exact good_map' (good_padded a f x s) _ fun ⟨_, _⟩ => rfl
  | ask z k ih =>
    unfold State.fastSettle
    cases s.runs[c]? with
    | none => exact good_pure _ rfl
    | some a => exact good_bind (good_serve s a z) fun r => ih r.1 r.2
theorem good_enter (e : Entry G) (s : State G) : Good s (State.enter realHooks e s) := by
  unfold State.enter
  dsimp only
  split
  · refine good_bind' ?_
    rintro ⟨_, p⟩
    exact (good_settle _ p _).of_same rfl
  · exact (good_settle _ _ _).of_same rfl
  · exact (good_settle _ _ _).of_same rfl
theorem good_stateAnswer (x : OnlineMove G) (s : State G) : Good s (State.answer realHooks x s) := by
  cases x with
  | ora z => exact good_map fun _ => rfl
  | look => exact good_pure _ rfl
  | peek c r =>
    dsimp only [State.answer]
    split
    · exact good_map fun _ => rfl
    · exact good_pure _ rfl
  | next c r p =>
    dsimp only [State.answer]
    split
    · split
      · rename_i y _
        cases y with
        | inl x => exact good_pure _ rfl
        | inr k => exact (good_settle c k _).of_same rfl
      · exact good_pure _ rfl
    · exact good_pure _ rfl
  | sign c ts msg =>
    dsimp only [State.answer]
    split
    · split
      · split_ifs
        all_goals first | exact (good_settle _ _ _).of_same rfl | exact good_pure _ rfl
      · exact good_pure _ rfl
    · exact good_pure _ rfl
  | fastSign c ts msg x =>
    dsimp only [State.answer]
    split
    · split
      · split_ifs
        all_goals first | exact (good_brief _ _ _ _).of_same rfl | exact good_pure _ rfl
      · exact good_pure _ rfl
    · exact good_pure _ rfl
  | fastNext c r x =>
    dsimp only [State.answer]
    split
    · exact (good_brief _ _ _ _).of_same rfl
    · exact good_pure _ rfl
end MoulinHelped.Adaptive
