import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.PostPlan
import MoulinMajority.Witness.Controls.RunShowDefs
import MoulinMajority.Witness.Runs.Pass
open MoulinMajority.Check
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {O Q : Type} {R : Q → Type} {α β : Type}

def skipLock : PartySteps G O Q R β → PartySteps G O Q R β
  | .done b => .done b
  | .fail => .fail
  | .send m k => if m.step matches .commit then skipLock (k {} 0) else .send m fun r l => skipLock (k r l)
  | .ask x k => .ask x fun y => skipLock (k y)

def NoLockF : PartySteps G O Q R β → Prop
  | .done _ => True
  | .fail => True
  | .send m k => (¬ m.step matches .commit) ∧ ∀ r l, NoLockF (k r l)
  | .ask _ k => ∀ y, NoLockF (k y)

theorem skipLock_bind : ∀ {p : PartySteps G O Q R α} (f : α → PartySteps G O Q R β), NoLockF p →
    skipLock (p.bind f) = p.bind fun a => skipLock (f a)
  | .done _, _, _ => rfl
  | .fail, _, _ => rfl
  | .send m k, f, h => by
    simp only [PartySteps.bind, skipLock, if_neg h.1]
    exact congrArg _ (funext fun r => funext fun l => skipLock_bind f (h.2 r l))
  | .ask x k, f, h => by
    simp only [PartySteps.bind, skipLock]
    exact congrArg _ (funext fun y => skipLock_bind f (h y))

theorem noLock_bind : ∀ {p : PartySteps G O Q R α} {f : α → PartySteps G O Q R β}, NoLockF p → (∀ a, NoLockF (f a)) →
    NoLockF (p.bind f)
  | .done a, _, _, hf => hf a
  | .fail, _, _, _ => trivial
  | .send m k, _, h, hf => ⟨h.1, fun r l => noLock_bind (h.2 r l) hf⟩
  | .ask x k, _, h, hf => fun y => noLock_bind (h y) hf

theorem noLock_pure (b : β) : NoLockF (pure b : PartySteps G O Q R β) := trivial
theorem noLock_flight (m : Outgoing G O) (h : ¬ m.step matches .commit) :
    NoLockF (exchange m : PartySteps G O Q R (Broadcast G × (Party G → Vals))) := ⟨h, fun _ _ => trivial⟩
theorem noLock_require (p : Prop) : NoLockF (require p : PartySteps G O Q R Unit) := by
  unfold require; split_ifs <;> trivial
theorem noLock_fitted (s : Finset (Party G)) (f : ℕ) (l : Party G → Vals) :
    NoLockF (fitted s f l : PartySteps G O Q R (ℕ → Vals)) := by
  unfold fitted; cases fit G.point s f l <;> trivial
theorem noLock_map (g : α → β) {p : PartySteps G O Q R α} (h : NoLockF p) : NoLockF (g <$> p) :=
  noLock_bind h fun _ => trivial
theorem noLock_listing (i : Party G) (s echo : Finset (Party G)) (x : O → Vals) :
    NoLockF (listing (Q := Q) (R := R) i s echo x) :=
  noLock_map _ (noLock_flight _ (by simp))
theorem noLock_shows (P : Plan) (t : Task G) (i : Party G) :
    ∀ (prog : Program Affine β) (at' : Bool → ℕ) (seen : List OpenedRelation) (n : ℕ) (x : PartyState G → Message G),
      NoLockF (P.openings t i prog at' seen n x) := by
  intro prog
  induction prog with
  | done b => intro _ _ _ _; trivial
  | fail => intro _ _ _ _; trivial
  | step c k ih => intro _ _ _ _; exact ⟨by simp, fun _ _ => ih _ _ _ _ _⟩

theorem noLock_coin (t : Task G3) (i : Party G3) (x : PartyState G3 → Vals) : NoLockF (openCoin t i x) := by
  unfold openCoin
  exact noLock_bind (noLock_listing _ _ _ _) fun _ => noLock_bind (noLock_fitted _ _ _) fun _ => trivial
theorem noLock_summing (t : Task G3) (i : Party G3) (n : ℕ) (Rd : Fold)
    (x : PartyState G3 → ℕ → Kp) :
    NoLockF (foldRound t i n Rd x) := by
  unfold foldRound
  exact noLock_bind (noLock_flight _ (by simp)) fun _ => trivial
theorem noLock_checkF (fit : Bool) (P : Plan) (t : Task G3) (i : Party G3) (l : List OpenedRelation) (n : ℕ) :
    NoLockF (checkF fit P t i l n) := by
  unfold checkF
  repeat (first
    | exact noLock_pure _
    | exact noLock_require _
    | exact noLock_fitted _ _ _
    | exact noLock_coin _ _ _
    | exact noLock_summing _ _ _ _ _
    | exact noLock_listing _ _ _ _
    | exact noLock_flight _ (by simp)
    | (refine noLock_bind ?_ fun _ => ?_)
    | split
    | trivial)

theorem skipLock_bind' {p : PartySteps G O Q R α} (f : α → PartySteps G O Q R β) (h : NoLockF p) :
    skipLock (p >>= f) = p >>= fun a => skipLock (f a) := skipLock_bind f h

theorem engineC_skip (fit pad : Bool) (P : Plan) (t : Task G3) (i : Party G3) :
    skipLock (engineC true fit pad P t i) = engineC false fit pad P t i := by
  unfold engineC
  simp (disch := first
    | exact noLock_flight _ (by simp)
    | exact noLock_require _
    | exact noLock_shows _ _ _ _ _ _ _ _
    | exact noLock_checkF _ _ _ _ _ _) only [skipLock_bind']
  rfl

theorem memberC_skip (fit pad : Bool) (P : Plan) (t : Task G3) (i : Party G3) (hk : t.slots = 0) (hn : t.receivers = ∅) :
    skipLock (memberC true fit pad P t i) = memberC false fit pad P t i := by
  unfold memberC
  rw [skipLock_bind' _ (noLock_flight _ (by simp))]
  congr 1; funext x
  simp only [if_neg (show ¬ t.slots ≠ 0 from fun h => h hk)]
  rw [skipLock_bind' _ (noLock_flight _ (by simp))]
  congr 1; funext y
  rw [if_pos hn, if_pos hn, engineC_skip]

theorem skipLock_fly {m : Outgoing G O} {k : Broadcast G → (Party G → Vals) → PartySteps G O Q R β} (h : ¬ m.step matches .commit) :
    skipLock (PartySteps.send m k) = PartySteps.send m fun r l => skipLock (k r l) := by
  simp only [skipLock, if_neg h]

theorem skipLock_lock {m : Outgoing G O} {k : Broadcast G → (Party G → Vals) → PartySteps G O Q R β} (h : m.step matches .commit) :
    skipLock (PartySteps.send m k) = skipLock (k {} 0) := by
  simp only [skipLock, if_pos h]
end MoulinMajority.Ablation.Game
