import Isa.Contract
/-! # Executions of the machine, without a bound on steps -/
namespace PQ
open Isa Isa.Core Isa.X86

/-- From `s` the machine reaches `s'` without a fault, with the trace `tr`; `u t` supplies the unspecified values of step `t`. -/
inductive Steps (env : Env) : (Nat → Loc → W) → State → State → List Event → Prop
  | done {u s} : Steps env u s s []
  | step {u s s1 e s' tr} : step env (u 0) s = some (s1, e) → Steps env (fun t => u (t + 1)) s1 s' tr → Steps env u s s' (e :: tr)

/-- The code satisfies the contract and computes `f`, for all inputs that satisfy `P`. The trace is a function of addresses and public inputs. -/
def Meets (env : Env) (p : Program) (c : Contract) (f : List W → List W) (P : List W → Prop) : Prop :=
  ∃ T : (Nat → W) → List W → List Event, ∀ β x s u, Layout env p c β → c.Pre env p β x s → P x →
    ∃ s', Steps env u s s' (T β (c.pub.map (x.getD · 0))) ∧ c.Post env p β x (f x) s s' ∧
      ∀ e ∈ T β (c.pub.map (x.getD · 0)), Event.Safe β (c.all p) e

theorem steps_iff {env u s s' tr} : Steps env u s s' tr ↔ ∃ n, run env n u s = some (s', tr) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | done => exact ⟨0, rfl⟩
    | step e _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, by simp only [run, e, h]⟩
  · obtain ⟨n, h⟩ := h
    induction n generalizing u s tr with
    | zero => cases h; exact .done
    | succ n ih =>
      simp only [run] at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i e1 _ _ _ e2; cases h; exact .step e1 (ih e2)

theorem meets_iff {env p c f P} : Meets env p c f P ↔ Valid env p c f P := by
  refine exists_congr fun T => forall₅_congr fun β x s u _ => forall₂_congr fun _ _ => ?_
  exact ⟨fun ⟨s', h, k⟩ => let ⟨n, h⟩ := steps_iff.1 h; ⟨n, s', h, k⟩, fun ⟨n, s', h, k⟩ => ⟨s', steps_iff.2 ⟨n, h⟩, k⟩⟩

end PQ
