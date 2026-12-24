import Sylvanite.Spec.Sponge.Lift
import Sylvanite.Spec.Final.Correct
/-! Liveness and correctness when the inputs are chosen by a program that calls the permutation. -/
open ENNReal
namespace Sylvanite.Sponge
open Final
variable {M R C Leak α : Type} (S : Sponge M R C)

/-- The program `A` with its calls of the permutation answered by `π`. -/
def fix (π : Equiv.Perm (R × C)) (A : Prog M R C α) : Comp M (fun _ => R) α :=
  A.subst fun
    | .inl q => .pure (q.ans π)
    | .inr m => Comp.ask (R := fun _ => R) m

/-- `A` stands for at most `q` calls of the permutation and hashes at most `l` blocks at a time. -/
def Bounded (l : ℕ) (A : Prog M R C α) (q : ℕ) : Prop := A.Cost S.calls q ∧ A.Cost (S.long l) 0

variable [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
  (T : Equiv.Perm (R × C) → Scheme M (fun _ => R) Leak) (ok : Bytes → List Bytes → Prop)

/-- The probability that `Scheme.honest` fails, for `T π` over a uniform `π`. -/
noncomputable def honestFails (A : Bytes → Bytes → Prog M R C (Bytes × List Bytes)) : ℝ≥0∞ :=
  mean fun π => ((T π).honest ok fun s pk => fix π (A s pk)).eval (S.hash π) false

/-- The same for `Scheme.blinds`. -/
noncomputable def blindFails (A : Prog M R C (Load × Bytes × List Bytes)) : ℝ≥0∞ :=
  mean fun π => ((T π).blinds ok (fix π A)).eval (S.hash π) false

end Sylvanite.Sponge
