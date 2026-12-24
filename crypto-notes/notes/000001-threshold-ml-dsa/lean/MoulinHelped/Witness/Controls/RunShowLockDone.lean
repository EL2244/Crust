import MoulinHelped.Witness.Controls.GameSame
import MoulinHelped.Witness.Controls.RunShowCopyHalfDefs
import MoulinHelped.Witness.Controls.RunShowWalkSkip
open MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {O Q : Type} {R : Q → Type} {α β : Type}

def DoneViaLock : PartySteps G O Q R β → Prop
  | .done _ => False
  | .fail => True
  | .send m k => (m.step matches .commit → ∃ b, ∀ r l, k r l = .done b) ∧
      (¬ m.step matches .commit → ∀ r l, DoneViaLock (k r l))
  | .ask _ k => ∀ y, DoneViaLock (k y)

theorem doneViaLock_bind : ∀ {p : PartySteps G O Q R α} (f : α → PartySteps G O Q R β), NoLockF p → (∀ a, DoneViaLock (f a)) →
    DoneViaLock (p.bind f)
  | .done a, _, _, hf => hf a
  | .fail, _, _, _ => trivial
  | .send _ _, f, h, hf => ⟨fun hm => absurd hm h.1, fun _ r l => doneViaLock_bind f (h.2 r l) hf⟩
  | .ask _ _, f, h, hf => fun y => doneViaLock_bind f (h y) hf

theorem doneViaLock_bind' {p : PartySteps G O Q R α} (f : α → PartySteps G O Q R β) (h : NoLockF p)
    (hf : ∀ a, DoneViaLock (f a)) : DoneViaLock (p >>= f) := doneViaLock_bind f h hf

theorem doneViaLock_after : ∀ (l : List (Got G)) (p : PartySteps G O Q R β) {m : Outgoing G O}
    {k : Broadcast G → (Party G → Vals) → PartySteps G O Q R β}, DoneViaLock p → p.after l = .send m k → DoneViaLock (.send m k)
  | [], p, _, _, h, he => by rw [PartySteps.after_nil] at he; rw [← he]; exact h
  | _ :: _, .done _, _, _, h, _ => h.elim
  | _ :: _, .fail, _, _, _, he => by cases he
  | r :: l, .send m' k', _, _, h, he => by
    simp only [PartySteps.after] at he
    by_cases hm : m'.step matches .commit
    · obtain ⟨b, hb⟩ := h.1 hm
      rw [hb] at he; cases l <;> cases he
    · exact doneViaLock_after l _ (h.2 hm r.1 r.2) he
  | _ :: _, .ask _ _, _, _, _, he => by cases he

theorem doneViaLock_engine (fit pad : Bool) (P : Plan) (t : Task G3) (i : Party G3) :
    DoneViaLock (engineC true fit pad P t i) := by
  unfold engineC
  refine doneViaLock_bind' _ (noLock_flight _ (by simp)) fun x => ?_
  rcases x with ⟨r, l⟩
  dsimp only
  refine doneViaLock_bind' _ (noLock_require _) fun _ => ?_
  refine doneViaLock_bind' _ (noLock_shows _ _ _ _ _ _ _ _) fun y => ?_
  rcases y with ⟨out, seen, n⟩
  dsimp only
  refine doneViaLock_bind' _ (noLock_checkF _ _ _ _ _ _) fun _ => ?_
  rw [if_pos rfl]
  exact ⟨fun _ => ⟨_, fun _ _ => rfl⟩, fun h => absurd rfl h⟩

theorem doneViaLock_member (P : Plan) (t : Task G3) (i : Party G3) (hk : t.slots = 0) (hn : t.receivers = ∅) :
    DoneViaLock (own P t i) := by
  show DoneViaLock (memberC true true true P t i)
  unfold memberC
  refine doneViaLock_bind' _ (noLock_flight _ (by simp)) fun _ => ?_
  rw [if_neg (show ¬ t.slots ≠ 0 from fun h => h hk)]
  refine doneViaLock_bind' _ (noLock_flight _ (by simp)) fun _ => ?_
  rw [if_pos hn]
  exact doneViaLock_engine true true P t i
theorem lock_at_last (T : Table G3) (δ : Party G3 → ℕ → Pair) (j : Party G3) (n : ℕ) {m : Outgoing G3 (PartyState G3)}
    {k : Broadcast G3 → (Party G3 → Vals) → PreCommit G3 (PrepResult G3)} (hf : Witness.after t3 j (LC t3 T δ walkR n) = .send m k)
    {r₀ : Broadcast G3} {l₀ : Party G3 → Vals} {κ : PrepResult G3} (hk : k r₀ l₀ = .done κ) :
    (m.step matches .commit) ∧ ∀ r l, k r l = .done κ := by
  have hD : DoneViaLock (PartySteps.send m k : PreCommit G3 (PrepResult G3)) := by
    have h0 : DoneViaLock (t3.plan.party t3 j) := by rw [← own_eq]; exact doneViaLock_member _ t3 j rfl rfl
    exact doneViaLock_after _ _ h0 hf
  by_cases hm : m.step matches .commit
  · obtain ⟨b, hb⟩ := hD.1 hm
    have hbk := hb r₀ l₀
    rw [hk] at hbk
    cases hbk
    exact ⟨hm, hb⟩
  · have := hD.2 hm r₀ l₀
    rw [hk] at this
    exact this.elim
end MoulinHelped.Ablation.Game
