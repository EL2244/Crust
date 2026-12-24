-- Counterpart under static corruption: `MoulinHelped.Proof.FlowBase`.
import MoulinHelped.Adaptive.Static.Model.Steps
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical
variable {G : Setup} {O Q α β : Type} {R : Q → Type}
variable {p : PartySteps G O Q R α} {l : List (Got G)} {s : Outgoing G O} {k : Broadcast G → (Party G → Vals) → PartySteps G O Q R α}

def PartySteps.Ends (p : PartySteps G O Q R α) (l : List (Got G)) (a : α) : Prop := p.after l = .done a ∧ (p.sent l).length = l.length
def PartySteps.cont : PartySteps G O Q R α → Option (Broadcast G → (Party G → Vals) → PartySteps G O Q R α) | .send _ k => some k | _ => none

@[simp] theorem PartySteps.after_done {a : α} : (PartySteps.done a : PartySteps G O Q R α).after l = .done a := by cases l <;> rfl
@[simp] theorem PartySteps.after_fail : (fail : PartySteps G O Q R α).after l = .fail := by cases l <;> rfl
@[simp] theorem PartySteps.after_ask {x : Q} {k : R x → PartySteps G O Q R α} : (ask x k).after l = .ask x k := by cases l <;> rfl
@[simp] theorem PartySteps.after_fly_nil : (PartySteps.send s k).after [] = .send s k := rfl
@[simp] theorem PartySteps.after_fly_cons {r : Got G} : (PartySteps.send s k).after (r :: l) = (k r.1 r.2).after l := rfl
@[simp] theorem PartySteps.sent_done {a : α} : (PartySteps.done a : PartySteps G O Q R α).sent l = [] := by cases l <;> rfl
@[simp] theorem PartySteps.sent_fail : (fail : PartySteps G O Q R α).sent l = [] := by cases l <;> rfl
@[simp] theorem PartySteps.sent_ask {x : Q} {k : R x → PartySteps G O Q R α} : (ask x k).sent l = [] := by cases l <;> rfl
@[simp] theorem PartySteps.sent_fly_nil : (PartySteps.send s k).sent [] = [s] := rfl
@[simp] theorem PartySteps.sent_fly_cons {r : Got G} : (PartySteps.send s k).sent (r :: l) = s :: (k r.1 r.2).sent l := rfl
theorem PartySteps.after_nil (p : PartySteps G O Q R α) : p.after [] = p := by cases p <;> rfl
theorem PartySteps.eq_fly_of_after (r : Got G) (h : p.after (r :: l) = .send s k) : ∃ s' k', p = .send s' k' := by
  cases p <;> simp_all

theorem PartySteps.after_append (p : PartySteps G O Q R α) (l l' : List (Got G)) : p.after (l ++ l') = (p.after l).after l' := by
  induction l generalizing p with
  | nil => rw [List.nil_append, after_nil]
  | cons r l ih => cases p <;> simp [ih]
theorem PartySteps.length_sent_le (p : PartySteps G O Q R α) (l : List (Got G)) : (p.sent l).length ≤ l.length + 1 := by
  induction l generalizing p with
  | nil => cases p <;> simp
  | cons r l ih => cases p <;> simp [ih]
theorem PartySteps.length_sent_of_fly (h : p.after l = .send s k) : (p.sent l).length = l.length + 1 := by
  induction l generalizing p with
  | nil => rw [after_nil] at h; subst h; rfl
  | cons r l ih => obtain ⟨s', k', rfl⟩ := eq_fly_of_after r h; simp [ih h]
theorem PartySteps.getLast_sent (h : p.after l = .send s k) : (p.sent l).getLast? = some s := by
  induction l generalizing p with
  | nil => rw [after_nil] at h; subst h; rfl
  | cons r l ih =>
    obtain ⟨s', k', rfl⟩ := eq_fly_of_after r h
    rw [sent_fly_cons, List.getLast?_cons, ih h]; rfl
theorem PartySteps.sent_append (h : p.after l = .send s k) (r : Got G) (l' : List (Got G)) :
    p.sent (l ++ r :: l') = p.sent l ++ (k r.1 r.2).sent l' := by
  induction l generalizing p with
  | nil => rw [after_nil] at h; subst h; rfl
  | cons r' l ih => obtain ⟨s', k', rfl⟩ := eq_fly_of_after r' h; simp [ih h]
theorem PartySteps.sent_take (p : PartySteps G O Q R α) (l : List (Got G)) (n : ℕ) : p.sent (l.take n) = (p.sent l).take (n + 1) := by
  induction l generalizing p n with
  | nil => cases p <;> simp
  | cons r l ih => cases n <;> cases p <;> simp [ih]
theorem PartySteps.sent_get {n : ℕ} : (p.sent l)[n]? = some s ↔ n ≤ l.length ∧ ∃ k, p.after (l.take n) = .send s k := by
  induction l generalizing p n with
  | nil => cases p <;> cases n <;> simp [eq_comm]
  | cons r l ih =>
    cases p with
    | send s' k' => cases n <;> simp [ih, eq_comm]
    | _ => simp
variable (f : α → PartySteps G O Q R β)
theorem PartySteps.bind_eq : p >>= f = p.bind f := rfl
end MoulinHelped.Adaptive
