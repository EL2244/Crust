-- Counterpart under static corruption: `MoulinHelped.Proof.FlowStBasic`.
import MoulinHelped.Adaptive.Static.Proof.FlowBase
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {O Q α β δ : Type} {R : Q → Type}

def PartySteps.stShape : PartySteps G O Q R α → Option (Outgoing G O ⊕ α) | .send s _ => some (.inl s) | .done a => some (.inr a) | _ => none

theorem PartySteps.st_fly_after_cons {s : Outgoing G O} {k : Broadcast G → (Party G → Vals) → PartySteps G O Q R α} (g : Got G) (l : List (Got G)) :
    (PartySteps.send s k).after (g :: l) = (k g.1 g.2).after l := rfl
theorem PartySteps.st_done_after {a : α} (l : List (Got G)) : (done a : PartySteps G O Q R α).after l = .done a := by
  cases l <;> rfl
theorem PartySteps.st_fail_after (l : List (Got G)) : (fail : PartySteps G O Q R α).after l = .fail := by cases l <;> rfl
theorem PartySteps.st_after_nil (p : PartySteps G O Q R α) : p.after [] = p := by cases p <;> rfl
theorem st_flight_bind (m : Outgoing G O) (f : Broadcast G × (Party G → Vals) → PartySteps G O Q R α) :
    (exchange m >>= f) = .send m fun r l => f (r, l) := rfl
theorem st_require_bind (c : Prop) (f : Unit → PartySteps G O Q R α) : (require c >>= f) = if c then f () else .fail := by
  unfold require; split <;> rfl
theorem st_fitted_bind (s : Finset (Party G)) (d : ℕ) (l : Party G → Vals) (f : (ℕ → Vals) → PartySteps G O Q R α) :
    (fitted s d l >>= f) = (fit G.point s d l).elim .fail f := by
  unfold fitted; cases fit G.point s d l <;> rfl
theorem st_done_bind (a : α) (f : α → PartySteps G O Q R β) : (PartySteps.done a >>= f) = f a := rfl
theorem st_pure_bind (a : α) (f : α → PartySteps G O Q R β) : (pure a >>= f) = f a := rfl
theorem st_fail_bind (f : α → PartySteps G O Q R β) : (PartySteps.fail >>= f) = .fail := rfl
theorem PartySteps.st_bind_assoc (x : PartySteps G O Q R α) (f : α → PartySteps G O Q R β) (g : β → PartySteps G O Q R δ) :
    (x >>= f) >>= g = x >>= fun a => f a >>= g := by
  induction x with
  | done a => rfl
  | fail => rfl
  | send s k ih => exact congrArg (PartySteps.send s) (funext fun r => funext fun l => ih r l)
  | ask x k ih => exact congrArg (ask x) (funext fun r => ih r)
theorem PartySteps.st_map_eq (f : α → β) (x : PartySteps G O Q R α) : f <$> x = x >>= fun a => pure (f a) := rfl
theorem PartySteps.stShape_fly {p : PartySteps G O Q R α} {s : Outgoing G O} : (∃ k, p = .send s k) ↔ p.stShape = some (.inl s) := by
  cases p <;> simp [stShape]
theorem PartySteps.stShape_done {p : PartySteps G O Q R α} {a : α} : p = .done a ↔ p.stShape = some (.inr a) := by
  cases p <;> simp [stShape]
theorem PartySteps.stShape_none {p : PartySteps G O Empty (fun _ => Unit) α} : p = .fail ↔ p.stShape = none := by
  cases p with
  | ask x _ => exact x.elim
  | _ => simp [stShape]
end MoulinHelped.Adaptive
