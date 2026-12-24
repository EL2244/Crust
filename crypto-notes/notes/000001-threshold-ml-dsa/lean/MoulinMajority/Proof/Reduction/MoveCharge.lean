import Moulin.Proof.Chain.MoveCharge
import MoulinMajority.Proof.Reduction.Plan
open Common.Hop
noncomputable section
namespace MoulinMajority.Reduction.Move
open Moulin.Proof Moulin.Proof.Chain Moulin.Proof.Chain.Move MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Classical Finset Function Shared.Games Common Shared.Gauss.Core
open Shared.Gauss (times conj)
open scoped ENNReal
variable (C : Caps) (a : ℝ) (g : (z : Ora) → z.Ans)

def mixed (x : Step) (k : KeyState) : X (Option (x.Value × KeyState)) :=
  if Moulin.Proof.Passes k.cls.row k.s then ideal C .tested x k else ideal C .moved x k
def Kept {β : Type} (k : KeyState) (r : Option (β × KeyState)) : Prop :=
  ∀ y ∈ r, y.2.cls = k.cls ∧ y.2.s = k.s ∧ (Fine C k → Fine C y.2)
variable {C a g}

theorem kept_none {β : Type} (k : KeyState) : Kept C k (none : Option (β × KeyState)) := fun _ h => nomatch h
theorem kept_some {β : Type} {k k' : KeyState} (b : β) (h : k'.cls = k.cls ∧ k'.s = k.s ∧ (Fine C k → Fine C k')) :
    Kept C k (some (b, k')) := fun _ e => by obtain rfl := Option.mem_some_iff.1 e; exact h
theorem kept (m : Form) (x : Step) (k : KeyState) : Leaves (Kept C k) (ideal C m x k) := by
  have all {β γ : Type} {P : γ → Prop} (p : X β) {f : β → X γ} (h : ∀ b, Leaves P (f b)) : Leaves P (p >>= f) :=
    leaves_bind (leaves_true p) fun b _ => h b
  cases x with
  | publish =>
    simp only [ideal]; split
    · exact all _ fun _ => all _ fun _ => kept_some _ ⟨rfl, rfl, id⟩
    · exact kept_none k
  | use u =>
    simp only [ideal, step]; split
    · exact leaves_map _ fun | none => kept_none k | some _ => kept_some _ ⟨rfl, rfl, id⟩
    · exact kept_none k
  | mask j rid =>
    simp only [ideal, step, keygenFree]; split_ifs with _ h h
    · exact leaves_map _ fun _ => kept_some _ ⟨rfl, rfl, fine_add _ h.1 h.2.1⟩
    · exact kept_none k
    · exact all _ fun _ => kept_some _ ⟨rfl, rfl, fine_add _ h.1 h.2.1⟩
    · exact kept_none k
  | seed j =>
    simp only [ideal, step, keygenFree]; split_ifs <;> split
    all_goals first | exact kept_none k | exact leaves_map _ fun _ => kept_some _ ⟨rfl, rfl, fine_put _ _⟩
  | sums j =>
    simp only [ideal, step, keygenFree]; split_ifs <;> split
    · exact leaves_map _ fun _ => kept_some _ ⟨rfl, rfl, fine_put _ _⟩
    · exact kept_none k
    · exact all _ fun _ => all _ fun _ => kept_some _ ⟨rfl, rfl, fine_put _ _⟩
    · exact kept_none k
end MoulinMajority.Reduction.Move
