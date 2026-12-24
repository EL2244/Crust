import Quantum.Lift.Proof.Degree
import Quantum.Witness.GroverTop
/-! # Witnesses for the rules by degree -/
noncomputable section
namespace Quantum.DegreeWitness
open Classical Common

/-- An adversary that makes classical calls alone. -/
def plain {Z : Type} {V : Z → Type} (p : Prog Z V Prop) : Attacker Unit Z V Prop := ⟨Wit.one 2, Wit.first 2, fun _ => after p .ret⟩
/-- One call tells a fair bit from a sure one with the gap 1/2. The premises of `Tilted` and `Mixed` hold at the share 1, so the
call must count in the degree. -/
def Sees : Prop := let A := plain (V := fun _ : Unit => Bool) (.ask () fun b => .ret (b = true))
  A.Caps (fun _ => true) 0 0 0 1 ∧ (Env.random fun _ => unif Bool).Pr (A.shadow ()) = 1 / 2 ∧
  (Env.random fun _ => .pure true).Pr (A.shadow ()) = 1 ∧
  ∀ v, |(PMF.pure true v).toReal - (unif Bool v).toReal| ≤ 1 * (unif Bool v).toReal
/-- Two calls tell a random function on two points from a random permutation with the gap 1/2. -/
def Collides : Prop := let A := plain (V := fun _ : Bool => Bool) (.ask false fun a => .ask true fun b => .ret (a = b))
  A.Caps (fun _ => true) 0 0 0 2 ∧ (Env.random fun _ => unif Bool).Pr (A.shadow ()) = 1 / 2 ∧
  ∀ π : Equiv.Perm Bool, (Env.random fun z => .pure (π z)).Pr (A.shadow ()) = 0
theorem one : mass (Wit.first 2) = 1 := Wit.deutsch_holds.1.1
theorem sees : Sees := by
  refine ⟨⟨one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ?_, ?_, fun v => by cases v <;> norm_num⟩
  · rw [Env.Pr, Lifting.law_random]
    show (((unif Bool).bind fun b => PMF.pure (b = true)) True).toReal = _
    simp [PMF.bind_apply]
  · rw [Env.Pr, Lifting.law_random]
    show (((PMF.pure true).bind fun b => PMF.pure (b = true)) True).toReal = _
    simp
theorem collides : Collides := by
  have law (ν : Bool → PMF Bool) : (Env.random ν).law ((plain (V := fun _ : Bool => Bool)
      (.ask false fun a => .ask true fun b => .ret (a = b))).shadow ()) =
      (ν false).bind fun a => (ν true).bind fun b => .pure (a = b) := by
    rw [Lifting.law_random]
    refine (lazy_ask_none _ rfl).trans (congrArg _ (funext fun a => ?_))
    exact lazy_ask_none _ (@Function.update_of_ne _ _ (_) _ _ (by simp) _ _)
  refine ⟨⟨one, fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, ?_, fun π => ?_⟩
  · rw [Env.Pr, law]
    simp [PMF.bind_apply]
  · rw [Env.Pr, law]; simp
theorem witnesses : Sees ∧ Collides := ⟨sees, collides⟩
end Quantum.DegreeWitness
