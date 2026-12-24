import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Chain.OneLate
import MoulinMajority.Model.IdealSigner
import MoulinMajority.Model.Task
open Shared.Gauss Moulin.Proof.OneKey
noncomputable section
namespace MoulinMajority.AllKeys.End
open Classical Finset Function Common Moulin.Proof MoulinMajority.IdealSigner
open Shared.Games
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover)
open Shared.Gauss (Key)
open Common (Game Layer Nothing)
open scoped ENNReal
variable (C : Caps) (g : (z : Box.Ora) → z.Ans)

def KeepsRuns (y : IdealSigner.Step) (k : KeyState) (r : Option (y.Value × KeyState)) : Prop :=
  ∀ a ∈ r, a.2 = { k with runs := a.2.runs } ∧ (y ≠ .seed 0 → omega0 a.2 = omega0 k)
theorem step_leaves (y : IdealSigner.Step) (hy : y ≠ .publish) (hu : ∀ u, y ≠ .use u) (k : KeyState) :
    Leaves (KeepsRuns y k) (step C y k) := by
  have none' : KeepsRuns y k none := by simp [KeepsRuns]
  cases y with
  | publish => exact (hy rfl).elim
  | use u => exact (hu u rfl).elim
  | mask j rid =>
    simp only [step]
    split_ifs with h
    · intro D
      rintro _ ⟨⟩
      refine ⟨rfl, fun _ => ?_⟩
      simp only [omega0, List.lookup_append]
      rcases List.lookup 0 k.runs with _ | x
      · rcases j with _ | j <;> rfl
      · rfl
    · exact none'
  | seed j =>
    simp only [step]
    rcases e : List.lookup j k.runs with _ | ⟨rid, D, _ | ω, Xi⟩
    · exact none'
    · intro ω
      rintro _ ⟨⟩
      refine ⟨rfl, fun n => ?_⟩
      simp only [omega0, KeyState.put, lookup_put, if_neg fun h : 0 = j => n (h ▸ rfl)]
    · exact none'
  | sums j =>
    simp only [step]
    rcases e : List.lookup j k.runs with _ | ⟨rid, D, _ | ω, _ | Xi⟩
    · exact none'
    · exact none'
    · exact none'
    swap; · exact none'
    intro w Xi a ha
    obtain rfl := Option.some.inj ha
    refine ⟨rfl, fun _ => ?_⟩
    simp only [omega0, KeyState.put, lookup_put]
    split_ifs with h
    · subst h; simp [e]
    · rfl
theorem step_kept (y : IdealSigner.Step) (hy : y ≠ .publish) (hu : ∀ u, y ≠ .use u) (k : KeyState) :
    ∀ r ∈ (fixed g (step C y k)).support, KeepsRuns y k r :=
  fun r hr => Core.support_fixed g (step_leaves C y hy hu k) r hr
theorem omega_kept (k : KeyState) : ∀ r ∈ (fixed g (step C (.seed 0) k)).support, ∀ a ∈ r,
    omega0 a.2 = some a.1 := by
  refine fun r hr => Core.support_fixed g (?_ : Leaves (fun r : Option (Omega × KeyState) => ∀ a ∈ r,
    omega0 a.2 = some a.1) _) r hr
  simp only [step]
  rcases e : List.lookup 0 k.runs with _ | ⟨rid, D, _ | ω, Xi⟩
  · exact fun _ h => (Option.not_mem_none _ h).elim
  · intro ω
    rintro _ ⟨⟩
    simp [omega0, KeyState.put, lookup_put, e]
  · exact fun _ h => (Option.not_mem_none _ h).elim
end MoulinMajority.AllKeys.End
