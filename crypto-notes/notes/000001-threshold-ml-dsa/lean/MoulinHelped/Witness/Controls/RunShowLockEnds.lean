import MoulinHelped.Witness.Controls.GameSame
import MoulinHelped.Witness.Controls.RunShowCopyHalfTake
import MoulinHelped.Witness.Controls.RunShowWalkSkip
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {O Q : Type} {R : Q → Type} {α β : Type}

def LockEnds : PartySteps G O Q R β → Prop
  | .done _ => True
  | .fail => True
  | .send m k => (m.step matches .commit → ∀ r l, ∃ b, k r l = .done b) ∧ ∀ r l, LockEnds (k r l)
  | .ask _ k => ∀ y, LockEnds (k y)

theorem lockEnds_bind : ∀ {p : PartySteps G O Q R α} (f : α → PartySteps G O Q R β), NoLockF p → (∀ a, LockEnds (f a)) →
    LockEnds (p.bind f)
  | .done a, _, _, hf => hf a
  | .fail, _, _, _ => trivial
  | .send _ _, f, h, hf => ⟨fun hm => absurd hm h.1, fun r l => lockEnds_bind f (h.2 r l) hf⟩
  | .ask _ _, f, h, hf => fun y => lockEnds_bind f (h y) hf

theorem lockEnds_bind' {p : PartySteps G O Q R α} (f : α → PartySteps G O Q R β) (h : NoLockF p) (hf : ∀ a, LockEnds (f a)) :
    LockEnds (p >>= f) := lockEnds_bind f h hf

theorem lockEnds_after : ∀ (l : List (Got G)) (p : PartySteps G O Q R β), LockEnds p → LockEnds (p.after l)
  | [], p, h => by cases p <;> exact h
  | _ :: _, .done _, _ => trivial
  | _ :: _, .fail, _ => trivial
  | r :: l, .send _ k, h => lockEnds_after l (k r.1 r.2) (h.2 r.1 r.2)
  | _ :: _, .ask _ _, h => h
theorem lockEnds_engine (fit pad : Bool) (P : Plan) (t : Task G3) (i : Party G3) :
    LockEnds (engineC true fit pad P t i) := by
  unfold engineC
  refine lockEnds_bind' _ (noLock_flight _ (by simp)) fun x => ?_
  rcases x with ⟨r, l⟩
  dsimp only
  refine lockEnds_bind' _ (noLock_require _) fun _ => ?_
  refine lockEnds_bind' _ (noLock_shows _ _ _ _ _ _ _ _) fun y => ?_
  rcases y with ⟨out, seen, n⟩
  dsimp only
  refine lockEnds_bind' _ (noLock_checkF _ _ _ _ _ _) fun _ => ?_
  rw [if_pos rfl]
  exact ⟨fun _ _ _ => ⟨_, rfl⟩, fun _ _ => trivial⟩

theorem lockEnds_member (P : Plan) (t : Task G3) (i : Party G3) (hk : t.slots = 0) (hn : t.receivers = ∅) :
    LockEnds (own P t i) := by
  show LockEnds (memberC true true true P t i)
  unfold memberC
  refine lockEnds_bind' _ (noLock_flight _ (by simp)) fun _ => ?_
  rw [if_neg (show ¬ t.slots ≠ 0 from fun h => h hk)]
  refine lockEnds_bind' _ (noLock_flight _ (by simp)) fun _ => ?_
  rw [if_pos hn]
  exact lockEnds_engine true true P t i
theorem lockEnds_after3 (T : Table G3) (δ : Party G3 → ℕ → Pair) (j : Party G3) (n : ℕ) :
    LockEnds (Witness.after t3 j (LC t3 T δ walkR n)) := by
  show LockEnds ((t3.plan.party t3 j).after _)
  exact lockEnds_after _ _ (by rw [← own_eq]; exact lockEnds_member _ t3 j rfl rfl)

theorem no_lock_before {T : Table G3} {δ : Party G3 → ℕ → Pair} {N n : ℕ} (hcalm : CalmC t3 T δ walkR N)
    (hn : n + 2 < N) {j : Party G3} (hj : j ∈ t3.parties) {m : Outgoing G3 (PartyState G3)}
    {k : Broadcast G3 → (Party G3 → MoulinMajority.Vals) → PreCommit G3 (PrepResult G3)}
    (hf : Witness.after t3 j (LC t3 T δ walkR (n + 1)) = .send m k) : ¬ m.step matches .commit := by
  intro hm
  have hE := lockEnds_after3 T δ j (n + 1)
  rw [hf] at hE
  obtain ⟨b, hb⟩ := hE.1 hm (VC t3 T δ walkR (n + 1)).broadcast (VC t3 T δ walkR (n + 1)).broadcast.list
  obtain ⟨m', k', hm', -, -⟩ := hcalm.fly (n + 2) hn j hj
  rw [afterC_succ, hf] at hm'
  simp [PartySteps.after, hb] at hm'
end MoulinHelped.Ablation.Game
