import Sylvanite.Proof.Math.Quantum.PrfFirst
import Sylvanite.Proof.Math.Quantum.LocalInst
import Sylvanite.Spec.Math.Quantum.PrfInto
import Sylvanite.Proof.Defs.Lemmas.Eqns.Math.Quantum.PrfInto
/-! Lemmas for experiments on part of an oracle: the embedding `emb`, and evaluation, cost and outcome of `up` and `exp`. -/
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {Q Q' Y α : Type} {R : Q → Type} {R' : Q' → Type} {RY : Y → Type} {M : Reg Q}

namespace Into
variable (J : Into R R')

def emb : Emb R' R := ⟨fun q => some (J.img q), fun q q' _ _ h h' e => by
  cases h; cases h'; exact J.inj q q' e⟩

theorem eval_up (H) (c : Comp Q R α) : (c.subst J.up).eval H = c.eval (J.pull H) :=
  eval_subst_of _ _ _ (fun q => by simp [up, pull, PMF.pure_map]) c

variable [DecidableEq Q']

theorem exp_cost {c : Exp R M Y RY} {a b T : ℕ} {v : Y → ℕ}
    (h : c.Cost (weight a (Sum.elim (fun _ => b) v)) T) :
    (J.exp c).Cost (weight a (Sum.elim (fun _ => b) v)) T := by
  refine Cost.subst ?_ h
  rintro ((I | q) | q | y)
  exacts [Cost.ask _, Cost.ask _, ((Cost.ask _).map _).liftL.liftR, Cost.ask _]

theorem evalAt_exp (c : Exp R M Y RY) (g H) :
    evalAt ((J.exp c).with g) H = evalAt (c.with g) (J.pull H) := by
  simp only [evalAt, Exp.with, exp, subst_subst, run_subst]
  congr 2
  funext x s
  rcases x with (I | q) | q | y <;>
    simp [step, underS, stepAt, opAt, ansY, liftR, liftL, up, pull, query, PMF.pure_map]

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ q, Fintype (R' q)]
  [∀ q, Nonempty (R' q)]

theorem out_up (c : Comp Q R α) :
    Sylvanite.out (unif R') (c.subst J.up) [] = Sylvanite.out (unif R) c [] := by
  rw [Sylvanite.out, run_subst]
  refine run_fst_eq (fun L₁ L => J.emb.Joined L₁ [] L) (fun q L₁ L h => ?_) c J.emb.joined_nil
  simpa [up] using (J.emb.step_emb h (q := q) rfl).map_left

end Into
end Sylvanite.Quantum
