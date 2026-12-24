import Sylvanite.Spec.Math.Quantum.AlgCost
import Sylvanite.Spec.Games
/-! Quantum algorithms with no random oracle, and the operations that run a program on the compressed oracle from a table. -/
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
set_option linter.unusedSectionVars false

/-- The oracle with no inputs. -/
abbrev NoR : Empty → Type := fun _ => Unit

/-- A quantum algorithm with register `M`, classical calls `Y` and no random oracle. -/
abbrev Algo (M : Reg Empty) (Y : Type) (RY : Y → Type) := Prog NoR M Y RY

/-- Its meaning. -/
noncomputable def Algo.den {M : Reg Empty} {Y α : Type} {RY : Y → Type} (c : Algo M Y RY α) :
    Comp Y RY α := Quantum.den (fun e => e.elim) c

variable {Q Y α : Type} {R : Q → Type} {RY : Y → Type} [DecidableEq Q] [∀ q, Fintype (R q)]
  [∀ q, Nonempty (R q)] {M : Reg Q}

/-- The calls of a program, grouped as `alg` takes them. -/
def regroup : ∀ x : Op R M ⊕ (Q ⊕ Y), Comp (((Op R M ⊕ AP R) ⊕ (Part R → Unit)) ⊕ Y)
    (SumR (SumR (SumR OpR APR) fun _ => Unit) RY) (SumR OpR (SumR R RY) x)
  | .inl o => ask (R := SumR (SumR (SumR OpR APR) fun _ => Unit) RY) (.inl (.inl (.inl o)))
  | .inr (.inl q) =>
      ask (R := SumR (SumR (SumR OpR APR) fun _ => Unit) RY) (.inl (.inl (.inr (.ask q))))
  | .inr (.inr y) => ask (R := SumR (SumR (SumR OpR APR) fun _ => Unit) RY) (.inr y)

/-- The operations that run `c` on the compressed oracle from the table `L`. -/
noncomputable def ops (c : Prog R M (Q ⊕ Y) (SumR R RY) α) (L : Log Q R) :
    CProg Unit R NoR M ∅ Y RY (Option α) := Option.map Prod.fst <$> alg (c.subst regroup) L

end Sylvanite.Quantum
