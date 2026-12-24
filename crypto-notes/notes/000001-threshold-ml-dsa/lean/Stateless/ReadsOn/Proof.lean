import Stateless.ReadsOn.Statement
import Fips204.ReadsOn.Proof.Last
noncomputable section
namespace Stateless.Steps.ReadsOn
open Classical Common _root_.ReadsOn

theorem step : Step := fun P expandA J B => by
  have e (H) : winsAt H H expandA J B = (World.plain H expandA).Pr (uncapped H expandA J B) := by
    simp only [winsAt, uncapped, run, gameOn, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    rfl
  exact ⟨e, fun X => (e X.out).subst (motive := fun x => _ ≤ x + _) <|
    Env.pr_le_add_of_imp _ (run X.out expandA J B) fun a _ h => (passes_whole h.1).imp_left (⟨·, h.2⟩)⟩
theorem lead_of (h : UniqueAll65) : Lead := fun P X expandA J c n L B a b =>
  ((step P expandA J B).2 X).trans (add_le_add (h P X.out expandA J c n L B a b) le_rfl)
theorem pins : Pins := fun _ X E J B =>
  ⟨fun _ => pr_imp _ (run X.out E J B) fun _ h => passes_fixed h.1, fun h => pr_never _ (run X.out E J B) fun _ => h _⟩
end Stateless.Steps.ReadsOn
