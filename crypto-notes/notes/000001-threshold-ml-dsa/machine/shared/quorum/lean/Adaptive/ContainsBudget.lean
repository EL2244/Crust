import Adaptive.Side
/-! Controls: the statements under adaptive corruption keep the budgets of their solvers. No theorem uses them. -/
namespace Threshold.Moulin.Contains
open Skel
open E2E.AK (OQ)

/-- **The adversary against ML-KEM has both budgets**, and the solver of SelfTargetMSIS has its own. -/
theorem below_calls {x y D z e γ} (h : Below x y D z e γ) :
    D.Budget OQ.isUse (2 ^ 9 * (z.n + e)) ∧ D.Budget OQ.isTest (z.q + 2 ^ 34 * (z.n + e + 1)) := h.2
theorem bounds_calls {x y S z ν γ} (h : Bounds x y S z ν γ) : (S.kem.Budget OQ.isUse (2 ^ 9 * z.n) ∧ S.kem.Budget OQ.isTest (z.q + 2 ^ 34 * (z.n + 1))) ∧
    ∀ sb M t, Prog.Budget (fun _ => 1) (S.solve sb M t) (z.q + 2 ^ 34 * (z.n + 1)) := ⟨below_calls h.1, h.2⟩
/-- These budgets hold in SecureA, SureA and HiddenA. -/
theorem late_calls {code r₁ r₂ r₃ W z ν γ} :
    let kem (D : KemA) := D.Budget OQ.isUse (2 ^ 9 * z.n) ∧ D.Budget OQ.isTest (z.q + 2 ^ 34 * (z.n + 1))
    let all (S : RedA) := kem S.kem ∧ ∀ sb M t, Prog.Budget (fun _ => 1) (S.solve sb M t) (z.q + 2 ^ 34 * (z.n + 1))
    (SecureA code r₁ → ∀ A, Within some W A z ν γ → all (r₁ W A z)) ∧ (SureA code r₂ → ∀ A, Within some W A z ν γ → kem (r₂ W A z)) ∧
    (HiddenA code r₃ → ∀ A, Within some W A z ν γ → all (r₃ W A z)) :=
  ⟨fun h A a => bounds_calls (h W A z ν γ a), fun h A a => below_calls (h W A z ν γ a), fun h A a => bounds_calls (h W A z ν γ a)⟩
end Threshold.Moulin.Contains

/-- info: 'Threshold.Moulin.Contains.below_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.below_calls
/-- info: 'Threshold.Moulin.Contains.bounds_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.bounds_calls
/-- info: 'Threshold.Moulin.Contains.late_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.late_calls
